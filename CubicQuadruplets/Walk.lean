module

public import CubicQuadruplets.Averages
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Multiplication by the observable as a weighted nearest-neighbour walk -/

namespace CubicQuadruplets
open Finset
@[expose] public section

/-- A symmetric power can step down only from a positive index. -/
def down (i : ℕ) : ℤ := if i=0 then 0 else 1

/-- Constant coefficient of a power times a basis element. The angular
coordinate is bilateral and the other three coordinates are nonnegative. -/
def walk (a b : ℤ) : ℕ → ℤ → ℕ → ℕ → ℕ → ℤ
  | 0, h, i, j, k => if h=0 ∧ i=0 ∧ j=0 ∧ k=0 then 1 else 0
  | r+1, h, i, j, k =>
    a*(walk a b r (h+1) i j k + walk a b r (h-1) i j k) -
    2*(walk a b r h (i+1) j k + down i * walk a b r h (i-1) j k) -
    2*(walk a b r h i (j+1) k + down j * walk a b r h i (j-1) k) +
    b*(walk a b r h i j (k+1) + down k * walk a b r h i j (k-1))

theorem symm_step (x : ℂ) (i : ℕ) :
    x*symmTrace x i = symmTrace x (i+1) + (down i : ℂ)*symmTrace x (i-1) := by
  cases i with
  | zero => simp [symmTrace,down]
  | succ i =>
    rw [show symmTrace x (i+1+1) = x*symmTrace x (i+1)-symmTrace x i by rw [symmTrace],Nat.add_sub_cancel]
    simp [down]

variable {α : Type} {S : ℝ → Finset α} {g x y z w : α → ℂ} {c : ℂ}

set_option maxHeartbeats 1000000 in
theorem iterate_form (hf : Functional S g x y z w c) (hg : ∀ X, ∀ p ∈ S X, g p ≠ 0)
    (a b : ℤ) (r : ℕ) (h : ℤ) (i j k : ℕ) (hd : h.natAbs+i+j+k+r ≤ 4) :
    HasMean S (fun p => w p*tensor g x y z h i j k p * form a b g x y z p ^ r)
      ((walk a b r h i j k : ℂ)*c) := by
  induction r generalizing h i j k with
  | zero =>
    apply (hf h i j k hd).change
    · intros
      simp
    · simp [walk,ite_mul]
  | succ r ih =>
    have u := ((ih (h+1) i j k (by omega)).add (ih (h-1) i j k (by omega))).scale a
    have v := ((ih h (i+1) j k (by omega)).add
      ((ih h (i-1) j k (by omega)).scale (down i))).scale 2
    have v' := ((ih h i (j+1) k (by omega)).add
      ((ih h i (j-1) k (by omega)).scale (down j))).scale 2
    have v'' := ((ih h i j (k+1) (by omega)).add
      ((ih h i j (k-1) (by omega)).scale (down k))).scale b
    apply (((u.sub v).sub v').add v'').change
    · intro X p hp
      have hn := hg X p hp
      simp only [tensor,zpow_add₀ hn,zpow_sub₀ hn,zpow_one,div_eq_mul_inv,pow_succ (form _ _ _ _ _ _ _)]
      let m := w p * g p ^ h * form a b g x y z p ^ r
      conv_rhs => rhs;rhs; unfold form
      linear_combination
        2*m*symmTrace (y p) j*symmTrace (z p) k*symm_step (x p) i +
        2*m*symmTrace (x p) i*symmTrace (z p) k*symm_step (y p) j -
        (b:ℂ)*m*symmTrace (x p) i*symmTrace (y p) j*symm_step (z p) k
    · rw [walk]
      push_cast
      ring

/-- Only indices through degree four are needed. -/
theorem moment_of_functional (hf : Functional S g x y z w c) (hg : ∀ X, ∀ p ∈ S X, g p ≠ 0)
    (a b : ℤ) (r : ℕ) (hr : r ≤ 4) :
    HasMean S (fun p => w p * form a b g x y z p ^ r) ((walk a b r 0 0 0 0 : ℂ)*c) := by
  simpa only [tensor,zpow_zero,symmTrace,one_mul,mul_one] using
    iterate_form hf hg a b r 0 0 0 0 (by simpa)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The two rows for degrees zero through four, computed by the proved recursion. -/
theorem walk_values :
    (List.range 5).map (fun r => walk (-4) (-2) r 0 0 0 0) = [1,0,44,0,4224] ∧
    (List.range 5).map (fun r => walk 2 1 r 0 0 0 0) = [1,0,17,0,738] := by
  decide +kernel

end
end CubicQuadruplets
