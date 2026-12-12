import Std

/-!
Kernel checks of the rational barriers and of the final estimates in the
Hamiltonian note. The short table of upper budgets is an input. Loop
identities, differential estimates and limiting arguments remain external.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace Rotor

structure Budget where
  order : Nat
  n : Rat
  x : Rat

def rows : List Budget :=
  [⟨1,4,1/3⟩, ⟨2,6,5/312⟩, ⟨2,8,61/3744⟩,
   ⟨3,4,1636/1000000⟩, ⟨3,6,280/1000000⟩, ⟨3,8,1383/1000000⟩,
   ⟨3,10,3050/1000000⟩, ⟨3,12,1478/1000000⟩,
   ⟨4,6,362/1000000⟩, ⟨4,8,417/1000000⟩, ⟨4,10,267/1000000⟩,
   ⟨4,12,524/1000000⟩, ⟨4,14,521/1000000⟩, ⟨4,16,162/1000000⟩]

def check (N : Nat) (t r w k α : Rat) : Bool := Id.run do
  let b := ((rows.filter fun a => a.order ≤ N).map fun a =>
    { a with x := a.x * t^a.order })
  let total := fun (f : Budget → Rat) => (b.map fun a => a.x * f a).sum
  let B := total fun _ => 1
  let M := total fun a => a.n
  let T := total fun a => a.n^2
  let p := total fun a => a.order
  let u := p - t/4
  let mut e := (0:Rat)
  let mut ee := (0:Rat)
  let mut ed := (0:Rat)
  for a in b do
    for z in b do
      if a.order + z.order > N then
        let l := a.n + z.n - 1
        let v := a.x*z.x
        e := e+v*l
        ee := ee+v*(l*l+1)
        ed := ed+v*l*(a.order+z.order : Nat)
  let g := e/(3-2*M)
  let C := ee+2*g*T
  let D := ed+2*g*(total fun a => (a.order:Rat)*a.n)
  if !(decide (M+r < 5/4 ∧ 0 < w ∧ 0 < r ∧
               4*M*r+2*r*r+C+3*w+3/10000 < 6*r ∧
               4*u*r+2*w*r+D+1/10000 < (3-t)*w)) then
    return false
  if k == 0 then return true
  let h := e+2*g*M
  let cut := (3*w+4*p*r+2*D)/(6-2*(M+r))
  let sub := (2*(M+r)*cut+4*p*r+2*D-h)/6
  let off := (4*M*r+2*r*r+C-h)/6
  let tail := B-t/3+g
  let saving := (1-α)*t
  let d := 2*(M-B+off-saving)/k
  let s := 2*(2*p-B+sub-saving/3)/k
  let z := 2*(u+w-saving/12)/k
  return decide (M+r < 7/6 ∧ B+g < 1/4 ∧ 0 < tail ∧ tail < 26/1000 ∧ 1/5 < (1-4*tail)*(1/4-3*(4/9)^2/32) ∧
      0 < k ∧ k < (1732/1000-tail)^2 ∧ (1732/1000:Rat)^2 < 3 ∧
      0 < α ∧ α < 1 ∧ k < 4*(1-2*tail)^2*α^2 ∧
      0 < z ∧ z < s ∧ s < d ∧ d < 1 ∧
      8 < k*(4-3*s-d*(1+z)) ∧ 16/7 < k*(1-s) ∧ 32/25 < k*(1-d))

theorem second : check 2 (1/2) (26/100) (9/100) (291/100) (91/100) = true :=
  by decide +kernel

theorem secondWeighted : check 2 (51/100) (32/100) (11/100) 0 0 = true :=
  by decide +kernel

theorem fourth : check 4 (2/3) (1/8) (37/1000) (2926/1000) (9/10) = true :=
  by decide +kernel

theorem fourthWeighted : check 4 (17/25) (1/5) (59/1000) 0 0 = true :=
  by decide +kernel

#print axioms second
#print axioms secondWeighted
#print axioms fourth
#print axioms fourthWeighted
end Rotor
