//! Separate walk check with a full base-six history. This has no prefix
//! tree, deletion criterion or permutation quotient. At width 11 it
//! visits 362,797,056 strings per round and needs about 4.2 GiB of RAM.
use std::io::{self, Read};
use std::thread;
const M: u64 = 100_000_000;
const BASE: usize = 7;
const P: usize = BASE.pow(6);
const STEP: [(i8, i8, i8); 6] = [
    (1, 0, 0),
    (-1, 0, 0),
    (0, 1, 0),
    (0, -1, 0),
    (0, 0, 1),
    (0, 0, -1),
];
const MISSING: u64 = 1_000_000_000;

fn past(mut code: usize, k: usize) -> u32 {
    // Code digits, from least to most significant, run newest to oldest.
    let mut p = (0_i8, 0_i8, 0_i8);
    let mut idx = 0;
    for _ in 0..k {
        let d = STEP[code % 6];
        code /= 6;
        p = (p.0 - d.0, p.1 - d.1, p.2 - d.2);
        if p == (0, 0, 0) {
            idx += P;
        }
        for j in 0..6 {
            if p == STEP[j] {
                idx += BASE.pow(j as u32);
            }
        }
    }
    u32::try_from(idx).unwrap()
}

#[derive(Clone, Copy)]
struct Entry {
    w: [u64; 6],
    drop: [u64; 6],
    err: u64,
    multiplier: u64,
}

fn main() {
    let mut s = String::new();
    io::stdin().read_to_string(&mut s).unwrap();
    let mut seq = s.split_whitespace().map(|a| a.parse::<u64>().unwrap());
    let k = seq.next().unwrap() as usize;
    let level = seq.next().unwrap() as usize;
    assert!(k % 2 == 1 && k <= 11 && level >= 1 && level <= (k + 1) / 2);
    let mut caps = Vec::new();
    for _ in 0..=level {
        caps.push((
            seq.next().unwrap(),
            seq.by_ref().take(level + 1).collect::<Vec<_>>(),
        ));
    }
    let mut weights = vec![];
    for _ in 0..=(k + 1) / 2 {
        let a = seq.next().unwrap();
        let b = seq.next().unwrap();
        let r = seq.next().unwrap();
        assert!(0 < b && b <= r && r <= a && a <= M);
        weights.push([a, b, r, r, r, r]);
    }
    assert!(seq.next().is_none());
    let mut table = vec![None; (1 + k / 2) * P];
    for (idx, entry) in table.iter_mut().enumerate() {
        let visits: [usize; 6] = std::array::from_fn(|i| (idx / BASE.pow(i as u32)) % BASE);
        if visits.iter().sum::<usize>() > (k + 1) / 2 {
            continue;
        }
        let prior = (idx / P).min(level);
        let (err, e) = &caps[prior];
        let mut multiplier = M;
        let mut w = [0; 6];
        let mut drop = [MISSING; 6];
        for i in 0..6 {
            let t = visits[i];
            w[i] = weights[t][i];
            multiplier = (multiplier * e[t.min(level)]).div_ceil(M);
            for j in t + 1..weights.len() {
                assert!(weights[j][i] <= w[i]);
                if j <= level {
                    drop[i] = drop[i].min((w[i] - weights[j][i]) / ((j - t) as u64));
                }
            }
        }
        *entry = Some(Entry {
            w,
            drop,
            err: *err,
            multiplier,
        });
    }
    let n = 6_usize.pow(k as u32);
    let jobs = std::env::args()
        .nth(1)
        .unwrap_or("3".into())
        .parse::<usize>()
        .unwrap();
    assert!((1..=16).contains(&jobs));
    let chunk = n.div_ceil(jobs);
    let mut code = vec![0_u32; n];
    thread::scope(|scope| {
        for (t, q) in code.chunks_mut(chunk).enumerate() {
            scope.spawn(move || {
                for (j, x) in q.iter_mut().enumerate() {
                    *x = past(t * chunk + j, k);
                }
            });
        }
    });
    eprintln!("full history {}", n);
    // Deliberately use a different seed magnitude and round upwards.
    let mut x = vec![800_000_000_u32; n];
    let mut y = x.clone();
    for step in 1..=48 {
        let r = thread::scope(|scope| {
            let old = &x;
            let data = &table;
            let mut handles = vec![];
            for (t, (a, b)) in y.chunks_mut(chunk).zip(code.chunks(chunk)).enumerate() {
                handles.push(scope.spawn(move || {
                    let mut smallest = i128::MAX;
                    let mut ok = true;
                    for (j, (dst, c)) in a.iter_mut().zip(b.iter()).enumerate() {
                        let i = t * chunk + j;
                        let e = data[*c as usize].as_ref().unwrap();
                        let next = (i * 6) % n;
                        let mut sum = 0_u64;
                        let mut fall = u64::MAX;
                        for d in 0..6 {
                            let v = old[next + d] as u64;
                            sum += v * e.w[d];
                            if e.drop[d] != MISSING {
                                fall = fall.min(v * e.drop[d]);
                            }
                        }
                        ok &= (fall as u128) * (M as u128) >= (sum as u128) * (e.err as u128);
                        let cost = (sum as u128) * (e.multiplier as u128);
                        let margin = (old[i] as i128) * (M as i128).pow(2) - cost as i128;
                        smallest = smallest.min(margin);
                        *dst = u32::try_from(cost.div_ceil((M as u128).pow(2))).unwrap();
                        assert!(*dst != 0);
                    }
                    (smallest, ok)
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().unwrap())
                .collect::<Vec<_>>()
        });
        let least = r.iter().map(|a| a.0).min().unwrap();
        if least > 0 {
            assert!(r.iter().all(|a| a.1));
            println!("PASS {} {} {} {}", n, step, least, x.iter().max().unwrap());
            return;
        }
        eprintln!("round {} minimum {}", step, least);
        std::mem::swap(&mut x, &mut y);
    }
    panic!("no witness");
}
