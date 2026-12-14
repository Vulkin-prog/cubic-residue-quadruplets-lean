module

public import CubicQuadruplets.Parameters
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The four-position identity, with its phase -/
namespace CubicQuadruplets
open Finset
open scoped ComplexConjugate
public section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {χ : F →*₀ ℂ} {a b c d : F}

theorem fractional_fibre (h : Cubic χ) (u v : F) (hn : v=0 → u ≠ 0) :
    (∑ w, if u=w*v then χ w else 0) = χ (u*v^2) := by
  by_cases hv : v=0
  · simp [hv,hn hv]
  have hi (w : F) : u=w*v ↔ w=u/v := by rw [eq_div_iff hv,eq_comm]
  simp only [hi,sum_ite_eq',mem_univ,ite_true]
  rw [div_eq_mul_inv,map_mul,map_mul,map_pow,inv_chi h]

theorem pencil_sum (h : Cubic χ) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ∑ v, χ v * (#{z : F | (z+a)*(z+b)=v*((z+c)*(z+d))} : ℂ) = four χ a b c d := by
  unfold four
  simp_rw [← sum_boole,mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [fractional_fibre h _ _ (no_indeterminacy hac had hbc hbd z),mul_pow,← mul_assoc]

omit [DecidableEq F] in
theorem sum_homothety {r : F} (hr : r ≠ 0) (h : Cubic χ) (f : F → ℂ) :
    ∑ v, χ v*f (r*v) = conj (χ r) * ∑ w, χ w * f w := by
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft₀ r hr)
  intro x
  change _ = conj (χ r) * (χ (r*x) * f (r*x))
  rw [conj_chi h,map_mul,← mul_assoc,← mul_assoc,← pow_succ,h.1 _ hr,one_mul]

/-- Corollary 2.1, with the point at infinity included and no isogeny premise. -/
theorem four_position (h₂ : ringChar F ≠ 2) (h : Cubic χ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    1+four χ a b c d = -conj (χ (ratio a b c d)) * (t (param a b c d) : ℂ) := by
  have ha := (param_regular h₂ hab hac had hbc hbd hcd).1
  have hr : ratio a b c d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hcd) (sub_ne_zero.mpr hab)
  have he := sum_congr (s₁:=univ) rfl fun v _ =>
    congrArg (χ v * ·) (pencil_count h₂ hab hac had hbc hbd hcd v)
  simp only [mul_add (χ _),mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,
    ite_true,map_one,chi_sum h,zero_add,pencil_sum h hac had hbc hbd] at he
  rw [sum_homothety hr h (fun u => L (u^2+param a b c d*u+1))] at he
  change _ = _ * mixed χ (param a b c d) at he
  rw [mixed_trace h₂ h ha] at he
  rw [add_comm,he]
  ring

/-- The two conjugate terms are real after the phase is combined. -/
theorem four_pair (h₂ : ringChar F ≠ 2) (h : Cubic χ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    four χ a b c d + conj (four χ a b c d) =
      -2 - beta χ (ratio a b c d) * (t (param a b c d) : ℂ) := by
  have he := four_position h₂ h hab hac had hbc hbd hcd
  have hf := congrArg (conj : ℂ → ℂ) he
  simp only [map_add,map_one,map_mul,map_neg,starRingEnd_self_apply,map_intCast] at hf
  unfold beta
  linear_combination he+hf

end
end CubicQuadruplets
