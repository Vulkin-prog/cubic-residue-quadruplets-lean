module

public import CubicQuadruplets.Character
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Quadratic fibres and the point at infinity -/
namespace CubicQuadruplets
open Finset
public section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem L_zero : L (0:F) = 0 := by simp [L]
theorem L_one : L (1:F) = 1 := by simp [L]
theorem L_mul (a b : F) : L (a*b) = L a * L b := by unfold L; rw [map_mul, Int.cast_mul]
theorem L_sq {x : F} (hx : x ≠ 0) : L (x^2) = 1 := by simp [L,quadraticChar_sq_one' hx]

theorem L_dilate {x : F} (hx : x ≠ 0) (y : F) : L (x^2*y) = L y := by
  rw [L_mul,L_sq hx,one_mul]

theorem L_inv (x : F) : L x⁻¹ = L x := by
  by_cases hx : x=0
  · simp [hx]
  rw [← L_dilate hx x⁻¹,show x^2*x⁻¹=x by field_simp]

theorem L_pair (x : F) : L x * L x = if x=0 then 0 else 1 := by
  by_cases hx : x=0
  · simp [hx,L_zero]
  rw [← L_mul,← pow_two,L_sq hx,ite_eq_right hx]

theorem L_square {a : F} (ha : a ≠ 0) (hs : IsSquare a) : L a = 1 := by
  simp [L,(quadraticChar_one_iff_isSquare ha).mpr hs]

theorem L_nonsquare {a : F} (hs : ¬IsSquare a) : L a = -1 := by
  simp [L,quadraticChar_neg_one_iff_not_isSquare.mpr hs]

theorem L_sum (h₂ : ringChar F ≠ 2) : ∑ x : F, L x = 0 := by
  unfold L
  norm_cast
  exact quadraticChar_sum_zero h₂

theorem square_count (h₂ : ringChar F ≠ 2) (c : F) :
    (#{x : F | x^2=c} : ℂ) = 1 + L c := by
  unfold L
  rw [add_comm]
  exact_mod_cast (by simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts h₂ c :
    (#{x : F | x^2=c} : ℤ) = quadraticChar F c + 1)

/-- For a nondegenerate quadratic the affine change is a permutation. -/
theorem quadratic_count (h₂ : ringChar F ≠ 2) (a b c : F) (ha : a ≠ 0) :
    (#{x : F | a*x^2+b*x+c=0} : ℂ) = 1 + L (b^2-4*a*c) := by
  have ht := Ring.two_ne_zero h₂
  rw [← square_count h₂]
  apply congrArg Nat.cast
  apply card_bij' (fun x _ => 2*a*x+b) (fun y _ => (y-b)/(2*a))
  · intro x hx
    simp only [mem_filter,mem_univ,true_and] at hx ⊢
    linear_combination 4*a*hx
  · intro y hy
    simp only [mem_filter,mem_univ,true_and] at hy ⊢
    field_simp
    linear_combination hy
  · intro x _
    field_simp
    ring
  · intro y _
    field_simp
    ring

/-- An affine linear equation loses one of the two projective roots.
The constant case has one double root at infinity. -/
theorem projective_count (h₂ : ringChar F ≠ 2) (a b c : F)
    (h : a = 0 → b = 0 → c ≠ 0) :
    (#{x : F | a*x^2+b*x+c=0} : ℂ) + (if a=0 then 1 else 0) = 1 + L (b^2-4*a*c) := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · simp [hb,h rfl hb,L_zero]
    have hu : ∀ x : F, b*x+c=0 ↔ x = -c/b := by
      intro x
      rw [eq_div_iff hb,mul_comm x b,eq_neg_iff_add_eq_zero]
    simp [hu,L_sq hb,Finset.filter_eq']
  rw [ite_eq_right ha,add_zero,quadratic_count h₂ _ _ _ ha]

/-- Recover the short Weierstrass trace from the quadratic sum. -/
theorem trace_sum (h₂ : ringChar F ≠ 2) (a b : F) :
    (trace a b : ℂ) = -∑ x : F, L (x^3+a*x+b) := by
  unfold trace points
  push_cast
  simp only [square_count h₂,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  ring

end
end CubicQuadruplets
