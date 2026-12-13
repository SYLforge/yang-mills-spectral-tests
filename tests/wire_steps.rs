//! Walk test by suffixes that can still contribute to a short return.
//! Signed permutations of the two transverse axes are quotiented out.
use std::io::{self, Read};
type Node = [u32; 6];
const SCALE: u64 = 100_000_000;

#[derive(Clone, Copy, Default)]
struct Track {
    hit: [u8; 6],
    prior: u8,
}
#[derive(Clone, Copy, Default)]
struct Context {
    pos: [i8; 3],
    hit: [u8; 6],
    prior: u8,
    used: usize,
    length: u8,
}

fn generate(c: Context, k: u8, tree: &mut Vec<Node>, meta: &mut Vec<Track>) -> u32 {
    let index = u32::try_from(tree.len()).unwrap();
    meta.push(Track {
        hit: c.hit,
        prior: c.prior,
    });
    tree.push([0; 6]);
    if c.length < k {
        for d in 0..(2 * c.used + 1).min(6) {
            let mut x = c;
            x.used = c.used.max(1 + d / 2);
            x.pos[d / 2] += if d & 1 == 0 { -1 } else { 1 };
            x.length += 1;
            let v = x.pos.iter().map(|q| q.unsigned_abs()).sum::<u8>();
            // After this prefix a return needs at least v further moves.
            if x.length + v > k + 1 {
                continue;
            }
            if v == 0 {
                x.prior += 1;
            }
            if v == 1 {
                let j = x.pos.iter().position(|p| *p != 0).unwrap();
                x.hit[2 * j + usize::from(x.pos[j] < 0)] += 1;
            }
            let q = generate(x, k, tree, meta);
            tree[index as usize][d] = q;
        }
    }
    index
}

// Recanonicalize an old letter d after taking a new step a.
// The tilted axis (letters 0,1) retains its sign and name.
fn change(a: usize, d: usize) -> usize {
    if a < 2 || d < 2 {
        d
    } else if d / 2 == a / 2 {
        2 + ((a ^ d) & 1)
    } else if d / 2 < a / 2 {
        d + 2
    } else {
        d
    }
}

fn move_rows(idx: u32, row: Node, stop: u8, tree: &[Node], goto: &mut [Node]) {
    goto[idx as usize] = row;
    for d in 0..6 {
        let child = tree[idx as usize][d];
        if child == 0 {
            continue;
        }
        let mut g = row;
        let mut mask = stop;
        for a in 0..6 {
            if stop >> a & 1 != 0 {
                continue;
            }
            let q = tree[row[a] as usize][change(a, d)];
            if q > 0 {
                g[a] = q
            } else {
                mask |= 1 << a
            }
        }
        move_rows(child, g, mask, tree, goto);
    }
}

fn main() {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut w = input.split_whitespace().map(|s| s.parse::<u64>().unwrap());
    let k = u8::try_from(w.next().unwrap()).unwrap();
    assert!((1..=11).contains(&k) && k % 2 == 1);
    let ell = w.next().unwrap() as usize;
    assert!(ell > 0 && ell <= (k as usize + 1) / 2);
    let mut loss = vec![];
    let mut edge = vec![];
    for _ in 0..=ell {
        loss.push(w.next().unwrap());
        let r: Vec<_> = (0..=ell).map(|_| w.next().unwrap()).collect();
        edge.push(r);
    }
    let mut weights = Vec::new();
    for _ in 0..=(k + 1) / 2 {
        let a = w.next().unwrap();
        let b = w.next().unwrap();
        let r = w.next().unwrap();
        assert!(0 < b && b <= r && r <= a && a <= SCALE);
        weights.push([a, b, r]);
    }
    assert!(w.next().is_none());
    for z in weights.windows(2) {
        assert!((0..3).all(|j| z[1][j] <= z[0][j]));
    }
    // Lower bounds for the decrease in the tilted arrival weight
    // per additional visit that an older part of the walk may reveal.
    let mut rebate = vec![[u64::MAX; 3]; ell + 1];
    for i in 0..ell {
        for j in i + 1..=ell {
            for a in 0..3 {
                rebate[i][a] = rebate[i][a].min((weights[i][a] - weights[j][a]) / (j - i) as u64);
            }
        }
    }

    let mut tree = Vec::new();
    let mut meta = Vec::new();
    generate(
        Context {
            used: 1,
            ..Default::default()
        },
        k,
        &mut tree,
        &mut meta,
    );
    let count = tree.len();
    assert!(count > 1);
    let mut goto = vec![[0; 6]; count];
    let [x, y, t, _, _, _] = tree[0];
    move_rows(0, [x, y, t, t, t, t], 0, &tree, &mut goto);
    drop(tree);
    // Each row still has all six continuations, including multiplicity.
    assert!(goto.iter().all(|row| row.iter().all(|&j| j > 0)));
    let mut y = vec![1_000_000_000_u32; count];
    let mut y1 = y.clone();
    for n in 1..=50 {
        let mut lo = i128::MAX;
        let mut hi = i128::MIN;
        let mut ok = true;
        // After one step the empty prefix never occurs.
        for idx in 1..count {
            let v = &weights;
            let p0 = ell.min(meta[idx].prior as usize);
            let mut tax = SCALE;
            let mut save = u64::MAX;
            let mut total = 0_u64;
            for a in 0..6 {
                let p = y[goto[idx][a] as usize] as u64;
                let r = meta[idx].hit[a] as usize;
                let dir = a.min(2);
                total += v[r][dir] * p;
                tax = (tax * edge[p0][r.min(ell)] + SCALE - 1) / SCALE;
                if r < ell {
                    save = save.min(rebate[r][dir] * p);
                }
            }
            ok &= (save as u128) * (SCALE as u128) >= (total as u128) * (loss[p0] as u128);
            total = u64::try_from(
                ((total as u128) * (tax as u128) + SCALE as u128 - 1) / (SCALE as u128),
            )
            .unwrap();
            let q = ((y[idx] as u64) * SCALE) as i128 - total as i128;
            hi = hi.max(q);
            lo = lo.min(q);
            y1[idx] = u32::try_from(total / SCALE).unwrap();
        }
        // The iteration only searches for a witness. Both final tests use
        // the entire word set, with exact integer comparisons.
        if lo > 0 {
            assert!(ok, "forgotten return");
            println!(
                "PASS {} {} {} {}",
                count - 1,
                n,
                lo,
                y.iter().max().unwrap()
            );
            return;
        }
        assert!(hi > 0 && !y1.contains(&0));
        std::mem::swap(&mut y1, &mut y);
    }
    panic!("no strict comparison");
}
