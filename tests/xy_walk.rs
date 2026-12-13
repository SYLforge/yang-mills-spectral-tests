//! Cubic walks. The weights and the final comparison use only integers.
//! Compile with --edition=2021 -O -C overflow-checks=yes.
//! Vertex 0 is both the empty prefix and a sentinel for an illegal continuation.
//! A letter d points *forward* along the walk. Words are newest letter first.
use std::io::{self, Read};
type Site = [i8; 3];
type Kids = [u32; 6];
const M: u64 = 100_000_000;

// Depth-first tree of canonical nonintersecting words.
// pos is an earlier position relative to the current endpoint, so subtract d.
fn build(
    pos: Site,
    used: usize,
    j: usize,
    k: usize,
    seen: &mut [Site; 20],
    nodes: &mut Vec<Kids>,
    hits: &mut Vec<u8>,
    mask: u8,
) -> u32 {
    let id = u32::try_from(nodes.len()).unwrap();
    nodes.push([0; 6]);
    hits.push(mask);
    if j < k {
        for a in 0..(2 * used + 1).min(6) {
            let mut p = pos;
            p[a / 2] += if a & 1 == 0 { -1 } else { 1 };
            let r = (p[0].abs() + p[1].abs() + p[2].abs()) as usize;
            if j + r > k || seen[..=j].contains(&p) {
                continue;
            }
            let mut b = mask;
            if r == 1 {
                let t = p.iter().position(|x| *x != 0).unwrap();
                b |= 1 << (2 * t + (p[t] < 0) as usize);
            }
            seen[j + 1] = p;
            let q = build(p, used.max(a / 2 + 1), j + 1, k, seen, nodes, hits, b);
            nodes[id as usize][a] = q;
        }
    }
    id
}
// Naming for an incoming a prepended to a canonical word.
// Its axis becomes first. Previously used axes keep their relative order.
fn rename(a: usize, d: usize) -> usize {
    if d / 2 == a / 2 {
        (a ^ d) & 1
    } else if d / 2 < a / 2 {
        d + 2
    } else {
        d
    }
}
const STEPS: [usize; 5] = [0, 2, 3, 4, 5];
// row contains the five suffix states after one more forward step.
// A stop bit freezes the kept length. Even then an older retained vertex
// coinciding with the proposed endpoint makes the step illegal.
fn propagate(i: u32, row: [u32; 5], stop: u8, tree: &[Kids], blocked: &[u8], out: &mut [[u32; 5]]) {
    out[i as usize] = row;
    for d in 0..6 {
        let q = tree[i as usize][d];
        if q == 0 {
            continue;
        }
        let mut h = row;
        let mut mask = stop;
        for (j, &a) in STEPS.iter().enumerate() {
            if blocked[q as usize] >> a & 1 != 0 {
                h[j] = 0;
                mask |= 1 << j;
            } else if mask >> j & 1 == 0 {
                let b = tree[h[j] as usize][rename(a, d)];
                if b == 0 {
                    mask |= 1 << j;
                } else {
                    h[j] = b;
                }
            }
        }
        propagate(q, h, mask, tree, blocked, out);
    }
}
// Maximize over every subset of the proposed steps, including the empty set.
// For each size and choice about going straight, take the largest turn entries.
fn maximal(v: &[u32; 5], x: &[u32], w: &[[u64; 2]; 6]) -> u64 {
    let next = v.map(|j| x[j as usize] as u64);
    let straight = next[0];
    let mut turns = [next[1], next[2], next[3], next[4]];
    turns.sort_unstable();
    let mut score = straight * w[1][0];
    let mut sum = 0;
    for j in 1..=4 {
        let t = turns[4 - j];
        if t == 0 {
            break;
        }
        sum += t;
        score = score.max(w[j][1] * sum);
        if straight > 0 {
            score = score.max(w[j + 1][0] * straight + w[j + 1][1] * sum);
        }
    }
    score
}

// Optional structural check. Reconstruct canonical words explicitly from the root.
// This version uses sums of forward letters and labels axes on first use.
fn direct(
    id: usize,
    l: usize,
    k: usize,
    word: &mut [usize; 18],
    tree: &[Kids],
    table: &[[u32; 5]],
) -> usize {
    let mut pos = [[0_i16; 3]; 19];
    let mut used = 0;
    for j in 0..l {
        let d = word[j];
        pos[j + 1] = pos[j];
        pos[j + 1][d / 2] += 1 - 2 * (d % 2) as i16;
        used = used.max(d / 2 + 1);
    }
    let mut n = 1;
    for d in 0..6 {
        let mut old = pos[l];
        old[d / 2] += 1 - 2 * (d % 2) as i16;
        let norm = old.iter().map(|t| t.unsigned_abs() as usize).sum::<usize>();
        let canon = d / 2 < used || d == 2 * used;
        let include = canon && l + 1 <= k && norm <= k - l && !pos[..=l].contains(&old);
        let cid = tree[id][d] as usize;
        assert_eq!(include, cid != 0);
        if include {
            word[l] = d;
            n += direct(cid, l + 1, k, word, tree, table);
        }
    }
    if id == 0 {
        return n;
    }
    for (j, &a) in [0, 2, 3, 4, 5].iter().enumerate() {
        let mut want = [0_i16; 3];
        want[a / 2] = 2 * (a % 2) as i16 - 1;
        let mut cur = 0;
        if !pos[..=l].contains(&want) {
            let mut labels = [99; 6];
            let mut next = 0;
            for i in 0..=l {
                let norm = (0..3)
                    .map(|c| (pos[i][c] - want[c]).unsigned_abs() as usize)
                    .sum::<usize>();
                if i >= k || norm > k - i {
                    break;
                }
                let d = if i == 0 { a } else { word[i - 1] };
                if labels[d] == 99 {
                    labels[d] = next;
                    labels[d ^ 1] = next + 1;
                    next += 2;
                }
                cur = tree[cur][labels[d]] as usize;
                assert_ne!(cur, 0);
            }
        }
        assert_eq!(table[id][j] as usize, cur)
    }
    n
}

// From a fixed first step the finite tree counts all exact walks to k+1.
// Additional regression check against tabulated c_n (OEIS A001412).
fn counts(t: &[[u32; 5]], k: usize) {
    let c: [u64; 19] = [
        1,
        6,
        30,
        150,
        726,
        3534,
        16926,
        81390,
        387966,
        1853886,
        8809878,
        41934150,
        198842742,
        943974510,
        4468911678,
        21175146054,
        100121875974,
        473730252102,
        2237723684094,
    ];
    let mut a = vec![1_u64; t.len()];
    a[0] = 0;
    let mut b = a.clone();
    for j in 1..=k + 1 {
        assert_eq!(6 * a[1], c[j]);
        if j == k + 1 {
            break;
        }
        for i in 1..t.len() {
            b[i] = t[i].iter().map(|&v| a[v as usize]).sum()
        }
        std::mem::swap(&mut a, &mut b);
    }
}

// No convergence assumption. A successful comparison verifies every row of
// the current vector. Its successor is only a search heuristic.
fn certify(t: &[[u32; 5]], w: &[[u64; 2]; 6]) {
    let mut x = vec![900_000_000_u32; t.len()];
    x[0] = 0;
    let mut y = x.clone();
    for j in 1..=48 {
        let mut least = i64::MAX;
        for idx in 1..t.len() {
            let cost = maximal(&t[idx], &x, w);
            let margin = i64::from(x[idx]) * M as i64 - i64::try_from(cost).unwrap();
            least = least.min(margin);
            y[idx] = u32::try_from(cost / M + 1).unwrap();
        }
        if least > 0 {
            let lo = x[1..].iter().min().unwrap();
            let hi = x[1..].iter().max().unwrap();
            assert!(*lo > 0 && x[0] == 0);
            println!("PASS {} {} {} {} {}", t.len() - 1, j, least, lo, hi);
            return;
        }
        std::mem::swap(&mut x, &mut y);
    }
    panic!("no strict comparison found");
}

fn main() {
    let mut raw = String::new();
    io::stdin().read_to_string(&mut raw).unwrap();
    let mut a = raw.split_whitespace().map(|v| v.parse::<u64>().unwrap());
    let k = usize::try_from(a.next().unwrap()).unwrap();
    assert!(k % 2 == 1 && k >= 1 && k <= 17);
    let audit = a.next().unwrap();
    assert!(audit <= 1);
    let ntests = a.next().unwrap();
    assert!(ntests >= 1);
    let cap = match k {
        15 => 13_000_000,
        17 => 229_530_100,
        _ => 1_000_000,
    };
    let mut tree = Vec::with_capacity(cap);
    let mut hits = Vec::with_capacity(cap);
    build([0; 3], 0, 0, k, &mut [[0; 3]; 20], &mut tree, &mut hits, 0);
    let n = tree.len();
    let mut table = vec![[0; 5]; n];
    propagate(0, [1; 5], 0, &tree, &hits, &mut table);
    drop(hits);
    if audit == 1 {
        assert_eq!(direct(0, 0, k, &mut [0; 18], &tree, &table), n)
    }
    drop(tree);
    if audit == 1 {
        counts(&table, k)
    }
    for _ in 0..ntests {
        let mut w = [[0; 2]; 6];
        for v in 1..=5 {
            w[v] = [a.next().unwrap(), a.next().unwrap()];
            assert!(0 < w[v][0] && w[v][0] <= w[v][1] && w[v][1] < M / 3);
        }
        certify(&table, &w);
    }
    assert!(a.next().is_none());
}
