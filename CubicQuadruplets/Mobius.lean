module

public import CubicQuadruplets.Quadratic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact pole accounting for two and three positions -/
namespace CubicQuadruplets
open Finset
open scoped ComplexConjugate
public section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {χ : F →*₀ ℂ}

omit [DecidableEq F] in
/-- Totalize a Möbius map by assigning its value at infinity to its pole. -/
theorem mobius_sum (a b k : F) (hab : a ≠ b) (hk : k ≠ 0) (f : F → ℂ) :
    (∑ z, f (k * (1+(a-b)*(z+b)⁻¹))) = ∑ z, f z := by
  let e := (Equiv.addRight b).trans ((Equiv.inv F).trans
    ((Equiv.mulLeft₀ (a-b) (sub_ne_zero.mpr hab)).trans
      ((Equiv.addLeft (1:F)).trans (Equiv.mulLeft₀ k hk))))
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem single_pole (b : F) (c : ℂ) : (∑ z, if z+b=0 then c else 0) = c := by
  simp [← eq_neg_iff_add_eq_zero]

omit [Fintype F] [DecidableEq F] in
theorem mobius_values (a b z : F) (hz : z+b ≠ 0) :
    1+(a-b)*(z+b)⁻¹=(z+a)/(z+b) := by
  field_simp
  ring

theorem L_cross (h₂ : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ z : F, L ((z+a)*(z+b)) = -1 := by
  have he (z : F) :
      L ((z+a)*(z+b)) + (if z+b=0 then 1 else 0) = L (1*(1+(a-b)*(z+b)⁻¹)) := by
    by_cases hz : z+b=0
    · simp [hz,L_zero,L_one]
    rw [ite_eq_right hz,add_zero,one_mul,mobius_values _ _ _ hz,← L_dilate hz ((z+a)/(z+b))]
    congr 1
    field_simp
  have h := sum_congr (s₁ := univ) rfl fun z _ => he z
  rw [sum_add_distrib,single_pole,mobius_sum _ _ _ hab one_ne_zero,L_sum h₂] at h
  exact eq_neg_iff_add_eq_zero.mpr h

theorem chi_pair (h : Cubic χ) {a b : F} (hab : a ≠ b) :
    ∑ z : F, χ (z+a) * χ (z+b)^2 = -1 := by
  have he (z : F) :
      χ (z+a) * χ (z+b)^2 + (if z+b=0 then 1 else 0) = χ (1*(1+(a-b)*(z+b)⁻¹)) := by
    by_cases hz : z+b=0
    · simp [hz]
    rw [ite_eq_right hz,add_zero,one_mul,mobius_values _ _ _ hz,div_eq_mul_inv,map_mul,inv_chi h]
  have hs := sum_congr (s₁ := univ) rfl fun z _ => he z
  rw [sum_add_distrib,single_pole,mobius_sum _ _ _ hab one_ne_zero,chi_sum h] at hs
  exact eq_neg_iff_add_eq_zero.mpr hs

/-- The projective triple sum, including its exact missing term. -/
theorem chi_triple (h : Cubic χ) {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ z : F, χ (z+a)*χ (z+b)*χ (z+c)) =
      jacobi χ * conj (χ ((b-a)*(c-a)*(c-b))) - 1 := by
  let k := (c-b)/(c-a)
  let d := (b-a)*(c-a)*(c-b)
  have h₁ := sub_ne_zero.mpr hac.symm
  have h₂ := sub_ne_zero.mpr hbc.symm
  have h₃ := sub_ne_zero.mpr hab.symm
  have hk : k ≠ 0 := div_ne_zero h₂ h₁
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero h₃ h₁) h₂
  let f (t : F) := χ t * χ (1-t) * conj (χ d)
  have hf : f k = 1 := by
    have hu : k*(1-k) = d*((c-a)⁻¹)^3 := by
      unfold k d
      field_simp
      ring
    unfold f
    rw [← map_mul,hu,map_mul,map_pow,h.1 _ (inv_ne_zero h₁),mul_one,
        conj_chi h,← pow_succ',h.1 _ hd]
  have he (z : F) :
      χ (z+a)*χ (z+b)*χ (z+c) + (if z+b=0 then 1 else 0) = f (k*(1+(a-b)*(z+b)⁻¹)) := by
    by_cases hz : z+b=0
    · simp [hz,hf]
    let t := k*((z+a)/(z+b))
    have ht : t*(1-t)*d⁻¹ * ((c-a)*(z+b))^3 = (z+a)*(z+b)*(z+c) := by
      unfold t k d
      field_simp
      ring
    rw [ite_eq_right hz,add_zero,mobius_values _ _ _ hz,← map_mul,← map_mul,← ht]
    rw [map_mul,map_pow,h.1 _ (mul_ne_zero h₁ hz),mul_one,map_mul,map_mul,inv_chi h]
    unfold f
    rw [conj_chi h]
  have hs := sum_congr (s₁ := univ) rfl fun z _ => he z
  rw [sum_add_distrib,single_pole,mobius_sum _ _ _ hab hk] at hs
  rw [← eq_sub_iff_add_eq] at hs
  simpa only [jacobi,f,d,sum_mul] using hs

end
end CubicQuadruplets
