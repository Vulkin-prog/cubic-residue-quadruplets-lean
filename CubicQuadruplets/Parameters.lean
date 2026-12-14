module

public import CubicQuadruplets.Mixed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The fractional quadratic pencil and its projective fibres -/
namespace CubicQuadruplets
open Finset
open scoped ComplexConjugate
public section

variable {F : Type} [Field F] {a b c d : F}

theorem param_diff (hab : a ≠ b) (hcd : c ≠ d) :
    param a b c d - 2 = 4*(a-d)*(b-c)/((a-b)*(c-d)) ∧
    param a b c d + 2 = 4*(a-c)*(b-d)/((a-b)*(c-d)) := by
  have ha := sub_ne_zero.mpr hab
  have hc := sub_ne_zero.mpr hcd
  unfold param
  constructor <;> field_simp <;> ring

theorem param_regular (h₂ : ringChar F ≠ 2)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    param a b c d ≠ 2 ∧ param a b c d ≠ -2 := by
  have h4 : (4:F) ≠ 0 := by
    rw [show (4:F) = 2^2 by ring]
    exact pow_ne_zero 2 (Ring.two_ne_zero h₂)
  obtain ⟨hl,hr⟩ := param_diff hab hcd
  constructor
  · rw [← sub_ne_zero,hl]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h4 (sub_ne_zero.mpr had)) (sub_ne_zero.mpr hbc))
      (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd))
  · rw [← sub_ne_zero,sub_neg_eq_add,hr]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h4 (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbd))
      (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd))

/-- The factorization of the short model discriminant. -/
theorem disc_factor (A : F) :
    -16*(4*(-(6*A+15))^3+27*(A^2+14*A+22)^2) = -432*(A-2)^3*(A+2) := by
  ring

theorem pencil_disc (hab : a ≠ b) (hcd : c ≠ d) (v : F) :
    (a+b-v*(c+d))^2-4*(1-v)*(a*b-v*c*d) =
    (a-b)^2*((ratio a b c d*v)^2+param a b c d*(ratio a b c d*v)+1) := by
  have ha := sub_ne_zero.mpr hab
  have hc := sub_ne_zero.mpr hcd
  unfold ratio param
  field_simp
  ring

theorem no_indeterminacy (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (z : F) (hz : (z+c)*(z+d)=0) : (z+a)*(z+b) ≠ 0 := by
  intro he
  rcases mul_eq_zero.mp hz with hz|hz <;> rcases mul_eq_zero.mp he with he|he <;>
    grind

variable [Fintype F] [DecidableEq F]

/-- Every solution of the pencil equation is counted here, including infinity. -/
theorem pencil_count (h₂ : ringChar F ≠ 2)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (v : F) :
    (#{z : F | (z+a)*(z+b) = v*((z+c)*(z+d))} : ℂ) + (if v=1 then 1 else 0) =
    1+L ((ratio a b c d*v)^2+param a b c d*(ratio a b c d*v)+1) := by
  have he (z : F) :
      (z+a)*(z+b) = v*((z+c)*(z+d)) ↔ (1-v)*z^2+(a+b-v*(c+d))*z+(a*b-v*c*d)=0 := by
    rw [← sub_eq_zero,show (z+a)*(z+b)-v*((z+c)*(z+d)) =
      (1-v)*z^2+(a+b-v*(c+d))*z+(a*b-v*c*d) by ring]
  have hn : 1-v=0 → a+b-v*(c+d)=0 → a*b-v*c*d ≠ 0 := by
    intro hv hl hc
    exact no_indeterminacy hac had hbc hbd (-c) (by simp) (by simpa using (he (-c)).mpr (by rw [hv,hl,hc];ring))
  have hs := projective_count h₂ (1-v) (a+b-v*(c+d)) (a*b-v*c*d) hn
  rw [pencil_disc hab hcd,L_dilate (sub_ne_zero.mpr hab)] at hs
  simpa only [he,show 1-v=0 ↔ v=1 by rw [sub_eq_zero,eq_comm]] using hs

end
end CubicQuadruplets
