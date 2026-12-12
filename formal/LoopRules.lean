import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
Polynomial identities used at the marked positions of a loop. The factors on
the right are arbitrary real quaternions. No integration or field-theoretic
claim is part of this file.
-/
set_option autoImplicit false
namespace LoopRules

structure Q where
  s : ℝ
  i : ℝ
  j : ℝ
  k : ℝ

def mul (a b : Q) : Q :=
  ⟨a.s*b.s - a.i*b.i - a.j*b.j - a.k*b.k,
   a.s*b.i + a.i*b.s + a.j*b.k - a.k*b.j,
   a.s*b.j + a.j*b.s + a.k*b.i - a.i*b.k,
   a.s*b.k + a.k*b.s + a.i*b.j - a.j*b.i⟩

infixl:70 " ⊙ " => mul

def rev (a : Q) : Q := ⟨a.s,-a.i,-a.j,-a.k⟩
def e1 : Q := ⟨0,1,0,0⟩
def e2 : Q := ⟨0,0,1,0⟩
def e3 : Q := ⟨0,0,0,1⟩

def axes (f : Q → ℝ) : ℝ := f e1 + f e2 + f e3

theorem twoLoops (a b : Q) :
    2 * axes (fun e => (e ⊙ a).s * (e ⊙ b).s) =
    (a ⊙ rev b).s - (a ⊙ b).s := by
  unfold axes e1 e2 e3 rev mul
  dsimp
  ring

theorem sameDirection (a b : Q) :
    2 * axes (fun e => (e ⊙ a ⊙ e ⊙ b).s) =
    -2*(a ⊙ b).s - 4*(a ⊙ rev b).s := by
  unfold axes e1 e2 e3 rev mul
  dsimp
  ring

theorem oppositeDirection (a b : Q) :
    -2 * axes (fun e => (e ⊙ a ⊙ e ⊙ b).s) =
    -2*(a ⊙ b).s + 8*a.s*b.s := by
  unfold axes e1 e2 e3 mul
  dsimp
  ring

theorem conjugateTrace (u a : Q) (h : u.s^2+u.i^2+u.j^2+u.k^2=1) :
    (u ⊙ a ⊙ rev u).s = a.s := by
  calc
    _ = a.s*(u.s^2+u.i^2+u.j^2+u.k^2) := by
      unfold rev mul
      dsimp
      ring
    _ = a.s := by rw [h,mul_one]

def mix (a b c d : ℝ) := a - b - c + d
noncomputable def avg (a b c d : ℝ) := (a+b+c+d)/4
noncomputable def x (a b c d : ℝ) := (a+b-c-d)/2
noncomputable def y (a b c d : ℝ) := (a-b+c-d)/2

theorem rectangle (a b c d α β γ δ : ℝ) :
    mix (a*α) (b*β) (c*γ) (d*δ) =
    mix a b c d * avg α β γ δ + avg a b c d * mix α β γ δ +
    x a b c d * y α β γ δ + y a b c d * x α β γ δ := by
  unfold mix avg x y
  ring

#print axioms twoLoops
#print axioms sameDirection
#print axioms oppositeDirection
#print axioms conjugateTrace
#print axioms rectangle
end LoopRules
