module

public import CubicQuadruplets.CM
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The 27 terms at ordinary sites and at the four exceptions

One member of each conjugate pair is retained in sectors. All
factorizations use a single cubic identity for the reference entry.
-/
namespace CubicQuadruplets
open scoped ComplexConjugate
noncomputable section
@[expose] public section

/-- The oriented half of the 26 nonconstant terms. -/
def sectors (x y z w : ℂ) : ℂ :=
  (x*y^2+x*z^2+x*w^2+y*z^2+y*w^2+z*w^2) +
  (x*y*z+x*y*w+x*z*w+y*z*w) +
  (x*y*z^2*w^2+x*z*y^2*w^2+x*w*y^2*z^2)

/-- The 27-term polynomial, including the terms at a missing entry. -/
def total (x y z w : ℂ) : ℂ :=
  1 + sectors x y z w + conj (sectors x y z w)

/-- Three times equality on nonzero cubic colours. -/
def match3 (x y : ℂ) : ℂ := 1+x^2*y+x*y^2

variable {F : Type} [Field F] {χ : F →*₀ ℂ}

theorem match_chi (h : Cubic χ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    match3 (χ x) (χ y) = if χ x=χ y then 3 else 0 := by
  by_cases e : χ x=χ y
  · rw [ite_eq_left e,match3,e,← pow_succ,← pow_succ',h.1 _ hy]
    ring
  rw [ite_eq_right e]
  have hn : χ (x/y) ≠ 1 := by
    rw [map_div₀,ne_eq,div_eq_one_iff_eq ((map_ne_zero χ).mpr hy)]
    exact e
  have he := (chi_trichotomy h _ (div_ne_zero hx hy)).resolve_left hn
  rw [map_div₀] at he
  have hn' := (map_ne_zero χ).mpr hy
  field_simp at he
  unfold match3
  linear_combination χ y * he - h.1 _ hy

theorem fourth (h : Cubic χ) (x : F) : (χ x^2)^2=χ x := by
  rw [← conj_chi h,← map_pow,← conj_chi h,starRingEnd_self_apply]

theorem ordinary_total (h : Cubic χ) {x : F} (hx : x ≠ 0) (y z w : F) :
    total (χ x) (χ y) (χ z) (χ w) =
    match3 (χ x) (χ y)*match3 (χ x) (χ z)*match3 (χ x) (χ w) := by
  simp only [total,sectors,match3,map_add,map_mul,map_pow,conj_chi h,fourth h]
  symm
  linear_combination (χ w^2*χ y^2*χ z^2 + χ w^2*χ y + χ w^2*χ z + χ w*χ x^3*χ y*χ z +
     χ w*χ y^2 + χ w*χ y*χ z + χ w*χ z^2 + χ x^2*(χ w^2*χ y*χ z +
     χ w*χ y^2*χ z + χ w*χ y*χ z^2) + χ x*(χ w^2*χ y^2*χ z +
     χ w^2*χ y*χ z^2 + χ w*χ y^2*χ z^2 + χ w*χ y + χ w*χ z + χ y*χ z) +
     χ y^2*χ z + χ y*χ z^2) * h.1 x hx

theorem missing_total (h : Cubic χ) (y z : F) :
    total 0 1 (χ y) (χ z) = match3 1 (χ y)*match3 1 (χ z) ∧
    total (χ z) (χ y) 1 0 = match3 1 (χ y)*match3 1 (χ z) ∧
    total 1 0 1 (χ y) = 3*match3 1 (χ y) ∧
    total (χ y) 1 0 1 = 3*match3 1 (χ y) := by
  simp only [total,sectors,match3,map_add,map_mul,map_pow,map_one,map_zero,conj_chi h,fourth h]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end
end
end CubicQuadruplets
