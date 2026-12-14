module

public import CubicQuadruplets.Four
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# CM traces from two power maps

Reorder the sum over x³ = y² + 27b² by ordinates. Factoring
y² + 27b² then gives the Jacobi sum directly, including both zeros.
-/
namespace CubicQuadruplets
open Finset
open scoped ComplexConjugate
public section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {χ : F →*₀ ℂ}

/-- For a short curve with zero linear coefficient, count first by ordinates. -/
theorem vertical (h : Cubic χ) (k : F) :
    (trace (0:F) (-k) : ℂ) =
    -((∑ y : F, χ (y^2+k)) + conj (∑ y : F, χ (y^2+k))) := by
  have he (x y : F) : y^2+0 = x^3+0*x+-k ↔ x^3=y^2+k := by
    simp only [add_zero,zero_mul,← sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm]
  have hw (x y : F) : y^2 = x^3+0*x+-k ↔ x^3=y^2+k := by simpa only [add_zero] using he x y
  have hp : (∑ x : F, (#{y : F | y^2=x^3+0*x+-k} : ℂ)) =
      ∑ y : F, (#{x : F | x^3=y^2+k} : ℂ) := by
    simp only [← sum_boole,hw]
    rw [sum_comm]
  unfold trace points
  push_cast
  rw [hp]
  simp only [cube_count h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,map_sum,conj_chi h]
  ring

omit [DecidableEq F] in
theorem jacobi_linear (χ : F →*₀ ℂ) (δ : F) (hn : (2:F)*δ ≠ 0) :
    ∑ y, χ (y^2-δ^2) = jacobi χ * χ (-4*δ^2) := by
  rw [jacobi,sum_mul]
  let e := (Equiv.mulLeft₀ (2*δ) hn).trans (Equiv.addRight (-δ))
  symm
  apply Fintype.sum_equiv e
  intro u
  change _ = χ ((2*δ*u + -δ)^2-δ^2)
  rw [← map_mul,← map_mul]
  congr 1
  ring

/-- All three CM curves are specializations of this formula. -/
theorem cm_trace (h₂ : ringChar F ≠ 2) (h : Cubic χ) {b : F} (hb : b ≠ 0) :
    (trace (0:F) (-27*b^2) : ℂ) =
    -(jacobi χ*conj (χ (2*b)) + conj (jacobi χ*conj (χ (2*b)))) := by
  obtain ⟨hn,δ,hδ⟩ := minus_three h
  have h₃ : (3:F) ≠ 0 := neg_ne_zero.mp hn
  have hd : δ ≠ 0 := by intro e; rw [e,zero_mul] at hδ; contradiction
  let d := δ*3*b
  have hds : d^2 = -(27*b^2) := by unfold d;linear_combination -9*b^2*hδ
  have hdn : 2*d ≠ 0 := mul_ne_zero (Ring.two_ne_zero h₂)
    (mul_ne_zero (mul_ne_zero hd h₃) hb)
  have he := jacobi_linear χ d hdn
  rw [neg_mul,vertical h (27*b^2)]
  simp only [hds,sub_neg_eq_add,show -4 * -(27*b^2) = 3^3*(2*b)^2 by ring,
    map_mul χ ((3:F)^3),map_pow,h.1 _ h₃,one_mul] at he
  rw [he,conj_chi h]

/-- The noncube CM traces satisfy one linear equation. In the cube case the
three values agree. -/
theorem twists (h₂ : ringChar F ≠ 2) (h : Cubic χ) :
    let c₀ := trace (0:F) (-27)
    let c₁ := trace (0:F) (-243)
    let c₂ := trace (0:F) (-2187)
    (χ 3 = 1 → c₀=c₁ ∧ c₁=c₂) ∧ (χ 3 ≠ 1 → c₀+c₁+c₂=0) := by
  dsimp only
  have h₃ : (3:F) ≠ 0 := neg_ne_zero.mp (minus_three h).1
  have he := cm_trace h₂ h (one_ne_zero : (1:F) ≠ 0)
  have hf := cm_trace h₂ h h₃
  have hg := cm_trace h₂ h (pow_ne_zero 2 h₃)
  rw [one_pow,mul_one,mul_one] at he
  rw [show (-27:F)*3^2 = -243 by ring,map_mul χ] at hf
  rw [show (-27:F)*(3^2)^2 = -2187 by ring,map_mul χ,map_pow] at hg
  constructor
  · intro hn
    rw [hn,mul_one] at hf
    rw [hn,one_pow,mul_one] at hg
    exact ⟨Int.cast_injective (α:=ℂ) (he.trans hf.symm),
      Int.cast_injective (α:=ℂ) (hf.trans hg.symm)⟩
  intro hn
  have hu := (chi_trichotomy h _ h₃).resolve_left hn
  have hh : jacobi χ*conj (χ 2) + jacobi χ*conj (χ 2*χ 3) +
      jacobi χ*conj (χ 2*χ 3^2) = 0 := by
    rw [← mul_add,← mul_add,← map_add,← map_add,
      show χ 2 + χ 2*χ 3 + χ 2*χ 3^2 = χ 2 * (1+χ 3+χ 3^2) by ring,
      hu,mul_zero,map_zero,mul_zero]
  have hh' := congrArg (conj : ℂ → ℂ) hh
  simp only [map_add,map_zero] at hh'
  apply Int.cast_injective (α:=ℂ)
  push_cast
  linear_combination he+hf+hg-hh-hh'

end
end CubicQuadruplets
