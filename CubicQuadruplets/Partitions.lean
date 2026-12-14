module

public import CubicQuadruplets.Boundary
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The three partitions of four consecutive positions -/
namespace CubicQuadruplets
open Finset
open scoped ComplexConjugate
public section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {χ : F →*₀ ℂ}

theorem third_model (h₂ : ringChar F ≠ 2) (h₃ : (3:F) ≠ 0) :
    t (10/3:F) = trace (-2835:F) 58158 := by
  apply Int.cast_injective (α:=ℂ)
  rw [t,trace_sum h₂,trace_sum h₂]
  congr 1
  have hn : (9:F) ≠ 0 := by rw [show (9:F) = 3^2 by ring];exact pow_ne_zero 2 h₃
  have hm : (27:F) ≠ 0 := by rw [show (27:F) = 3^3 by ring];exact pow_ne_zero 3 h₃
  apply Fintype.sum_equiv (Equiv.mulLeft₀ 9 hn)
  intro x
  simp only [Equiv.mulLeft₀_apply]
  rw [← L_dilate hm (x^3 + _ + _)]
  congr 1
  field_simp
  ring

omit [Fintype F] [DecidableEq F] in
theorem distinct_sites (h₂ : (2:F) ≠ 0) :
    (1:F) ≠ 2 ∧ (1:F) ≠ 3 ∧ (2:F) ≠ 3 := by
  refine ⟨?_,?_,?_⟩
  · intro he
    apply one_ne_zero (α:=F)
    linear_combination -he
  · intro he
    apply h₂
    linear_combination -he
  · intro he
    apply one_ne_zero (α:=F)
    linear_combination -he

omit [Fintype F] [DecidableEq F] in
theorem beta_inv (h : Cubic χ) (x : F) : beta χ (1/x) = beta χ x := by
  rw [beta,beta,one_div,inv_chi h,← conj_chi h,starRingEnd_self_apply,add_comm]

theorem partitions (h₂ : ringChar F ≠ 2) (h : Cubic χ) :
    let S := four χ 0 1 2 3 + four χ 0 2 1 3 + four χ 0 3 1 2
    S + conj S = -6 - 2*(trace (-99:F) 414:ℂ) - 2*(trace (-21:F) 37:ℂ) -
      beta χ 3*(trace (-2835:F) 58158:ℂ) := by
  have h2 := Ring.two_ne_zero h₂
  have h3 : (3:F) ≠ 0 := neg_ne_zero.mp (minus_three h).1
  have h1 := (one_ne_zero : (1:F) ≠ 0)
  obtain ⟨h12,h13,h23⟩ := distinct_sites h2
  have e1 := four_pair h₂ h h1.symm h2.symm h3.symm h12 h13 h23
  have e2 := four_pair h₂ h h2.symm h1.symm h3.symm h12.symm h23 h13
  have e3 := four_pair h₂ h h3.symm h1.symm h2.symm h13.symm h23.symm h12
  have r1 : ratio 0 1 2 (3:F) = 1 := by unfold ratio;field_simp;ring
  have r2 : ratio 0 2 1 (3:F) = 1 := by unfold ratio;field_simp;ring
  have r3 : ratio 0 3 1 (2:F) = 1/3 := by unfold ratio;field_simp;ring
  have p1 : param 0 1 2 (3:F) = 14 := by
    unfold param
    rw [show (0-1:F)*(2-3) = 1 by ring,div_one];ring
  have p2 : param 0 2 1 (3:F) = -1 := by
    unfold param
    rw [show (0-2:F)*(1-3) = 2^2 by ring];field_simp;ring
  have p3 : param 0 3 1 (2:F) = -(10/3) := by
    unfold param
    rw [show (0-3:F)*(1-2) = 3 by ring];field_simp;ring
  obtain ⟨ha,hb⟩ := param_regular h₂ h2.symm h1.symm h3.symm h12.symm h23 h13
  obtain ⟨hc,hd⟩ := param_regular h₂ h3.symm h1.symm h2.symm h13.symm h23.symm h12
  have t2 := opposite_trace h₂ h ha hb
  have t3 := opposite_trace h₂ h hc hd
  rw [p2,neg_neg] at t2
  rw [p3,neg_neg] at t3
  have hβ : beta χ 1=2 := by simp [beta];ring
  rw [r1,hβ,p1,t,show -(6*14+15:F) = -99 by ring,
      show (14:F)^2+14*14+22=414 by ring] at e1
  rw [r2,hβ,p2,t2,t,show -(6*1+15:F) = -21 by ring,
      show (1:F)^2+14*1+22=37 by ring] at e2
  rw [r3,beta_inv h,p3,t3,third_model h₂ h3] at e3
  simp only [map_add]
  linear_combination e1+e2+e3

end
end CubicQuadruplets
