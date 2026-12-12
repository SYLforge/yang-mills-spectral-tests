// Independent upper sums for the SU(2) logarithmic trial polynomial.
// rustc --edition=2021 -O -C overflow-checks=yes rotor_replay.rs
// Every uncollected branch gets a positive weight rounded towards +infinity.
// The representation uses directed edges, with no canonical word table.
const UNIT: u128 = 100_000_000_000_000_000;
type Pos = [i16; 3];

#[derive(Clone, Copy, Eq, PartialEq, Debug)]
struct Edge {
    start: Pos,
    axis: usize,
    step: i16,
}
impl Edge {
    fn end(self) -> Pos {
        let mut p = self.start;
        p[self.axis] += self.step;
        p
    }
    fn reverse(self) -> Edge {
        Edge {
            start: self.end(),
            step: -self.step,
            ..self
        }
    }
    fn rotate(self, turn: usize) -> Edge {
        let mut p = self.start;
        p.rotate_right(turn);
        Edge {
            start: p,
            axis: (self.axis + turn) % 3,
            ..self
        }
    }
    fn shift(self, offset: Pos) -> Edge {
        Edge {
            start: std::array::from_fn(|i| self.start[i] + offset[i]),
            ..self
        }
    }
}
type Word = Vec<Edge>;
type Product = Vec<Word>;

fn length(t: &Product) -> usize {
    t.iter().map(Vec::len).sum()
}

fn reduce(mut t: Product) -> Product {
    for a in t.iter_mut() {
        while !a.is_empty() {
            let n = a.len();
            for i in 0..n {
                assert_eq!(a[i].end(), a[(i + 1) % n].start);
            }
            match (0..n).find(|&i| a[i] == a[(i + 1) % n].reverse()) {
                None => break,
                Some(q) => {
                    a.rotate_left(q);
                    a.drain(0..2);
                }
            }
        }
        assert!(a.is_empty() || a.len() >= 4);
    }
    t.retain(|w| !w.is_empty());
    t
}

fn inverse(w: &[Edge]) -> Word {
    w.iter().rev().map(|&e| e.reverse()).collect()
}

fn join(mut other: Product, a: Word, mut b: Word, children: &mut Vec<(Product, u128)>) {
    if a[0] != b[0] {
        b = inverse(&b);
        b.rotate_right(1);
    }
    assert_eq!(a[0], b[0]);
    let mut short = other.clone();
    short.push([a.clone(), inverse(&b)].concat());
    other.push([a, b].concat());
    children.push((reduce(short), 1));
    children.push((reduce(other), 1));
}

#[derive(Default)]
struct Row {
    data: Vec<(Product, u128)>,
    count: u64,
    mass: [u128; 17],
}

fn visit(t: Product, scale: u128, row: &mut Row, keep: bool) {
    if t.is_empty() {
        return;
    }
    let n = length(&t);
    let mut denom = 3 * n as u128;
    let mut children = vec![];
    for p in 0..t.len() {
        for i in 0..t[p].len() {
            let e = t[p][i];
            for q in p..t.len() {
                let start = if p == q { i + 1 } else { 0 };
                for j in start..t[q].len() {
                    let f = t[q][j];
                    if e != f && e != f.reverse() {
                        continue;
                    }
                    let mut a = t[p].clone();
                    a.rotate_left(i);
                    let mut other = t.clone();
                    other.remove(q);
                    if p == q {
                        denom += 2;
                        let k = j - i;
                        if e == f {
                            other.push([a[..k].to_vec(), inverse(&a[k..])].concat());
                            children.push((reduce(other), 4));
                        } else {
                            other.push(a[1..k].to_vec());
                            other.push(a[k + 1..].to_vec());
                            children.push((reduce(other), 8));
                        }
                    } else {
                        other.remove(p);
                        let mut b = t[q].clone();
                        b.rotate_left(j);
                        join(other, a, b, &mut children);
                    }
                }
            }
        }
    }
    let weight = scale.div_ceil(denom);
    row.mass[n] += weight * n as u128;
    row.count += 1;
    let words = t.len();
    if keep {
        row.data.push((t, weight));
    }
    for (t, a) in children {
        assert!((length(&t), t.len()) < (n, words));
        visit(t, weight * a, row, keep);
    }
}

fn add_pairs(a: &Row, b: &Row, out: &mut Row, keep: bool) {
    for (x, c) in &a.data {
        for (y, d) in &b.data {
            let scale = (c * d).div_ceil(2 * UNIT);
            for p in 0..x.len() {
                for i in 0..x[p].len() {
                    let e = x[p][i];
                    for q in 0..y.len() {
                        for j in 0..y[q].len() {
                            let h = y[q][j];
                            let turn = (3 + e.axis - h.axis) % 3;
                            let dest = if e.step == h.step { e.start } else { e.end() };
                            let offset = std::array::from_fn(|k| dest[k] - h.rotate(turn).start[k]);
                            let mut other = x.clone();
                            let mut m = other.remove(p);
                            m.rotate_left(i);
                            let mut z: Product = y
                                .iter()
                                .map(|w| w.iter().map(|&f| f.rotate(turn).shift(offset)).collect())
                                .collect();
                            let mut n = z.remove(q);
                            n.rotate_left(j);
                            other.append(&mut z);
                            let mut terms = vec![];
                            join(other, m, n, &mut terms);
                            for (v, a) in terms {
                                visit(v, a * scale, out, keep);
                            }
                        }
                    }
                }
            }
        }
    }
}

fn main() {
    let mut p = [0, 0, 0];
    let mut w = vec![];
    for (axis, step) in [(0, 1), (1, 1), (0, -1), (1, -1)] {
        let e = Edge {
            start: p,
            axis,
            step,
        };
        w.push(e);
        p = e.end();
    }
    let mut first = Row::default();
    visit(vec![w], UNIT, &mut first, true);
    let mut rows = vec![Row::default(), first];
    for n in 2..=4 {
        let mut row = Row::default();
        for j in 1..n {
            add_pairs(&rows[j], &rows[n - j], &mut row, n < 4);
        }
        rows.push(row);
    }
    for (j, r) in rows.iter().enumerate().skip(1) {
        println!("order {}   paths {}", j, r.count);
        for (n, x) in r.mass.iter().enumerate() {
            if *x != 0 {
                println!(
                    "  length {:2}   {}/{}    {}",
                    n,
                    x,
                    UNIT,
                    (x * 100000000).div_ceil(UNIT)
                );
            }
        }
    }
    let mut b = [[0u128; 17]; 5];
    for (i, x) in [1636, 280, 1383, 3050, 1478].iter().enumerate() {
        b[3][4 + 2 * i] = *x;
    }
    for (i, x) in [362, 417, 267, 524, 521, 162].iter().enumerate() {
        b[4][6 + 2 * i] = *x;
    }
    for j in [3, 4] {
        for n in 0..=16 {
            assert!(rows[j].mass[n] * 1_000_000 <= UNIT * b[j][n]);
        }
    }
    assert_eq!(
        [rows[1].count, rows[2].count, rows[3].count, rows[4].count],
        [1, 40, 14656, 12762592]
    );
    println!("PASS   third and fourth order upper sums");
}
