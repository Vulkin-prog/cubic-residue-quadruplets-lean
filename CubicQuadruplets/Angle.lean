module

public import CubicQuadruplets.Perturb
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The angular parameter from the same cubic character as the windows -/
namespace CubicQuadruplets
open Finset
open scoped ComplexConjugate
noncomputable section
@[expose] public section

variable {p : ℕ} [Fact p.Prime] {χ : ZMod p →*₀ ℂ}

/-- A direct application of the Jacobi product formula in Mathlib. -/
theorem jacobi_norm (h : Cubic χ) : jacobi χ * conj (jacobi χ) = p := by
  let μ : MulChar (ZMod p) ℂ := { χ.toMonoidHom with
    map_nonunit' := fun a ha => by
      change χ a = 0
      rw [isUnit_iff_ne_zero,not_not] at ha
      rw [ha,map_zero] }
  have hμ (a) : μ a = χ a := rfl
  obtain ⟨x,hx,hx'⟩ := h.2
  have hn : μ ≠ 1 := by
    intro he
    apply hx'
    rw [← hμ,he,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  have hs : μ*μ ≠ 1 := by
    intro he
    have hu := congrArg (fun ν : MulChar (ZMod p) ℂ => ν x) he
    change (μ*μ) x = (1:MulChar (ZMod p) ℂ) x at hu
    rw [MulChar.mul_apply,hμ,← pow_two,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)] at hu
    have ht := h.1 x hx
    rw [pow_succ,hu,one_mul] at ht
    exact hx' ht
  have hc : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n,ringChar.eq_zero]
    exact (Fact.out (p:=p.Prime)).ne_zero.symm
  have he := jacobiSum_mul_jacobiSum_inv hc hn hn hs
  rw [ZMod.card] at he
  simp only [jacobi,jacobiSum,map_sum,map_mul,MulChar.inv_apply',hμ,inv_chi h,conj_chi h] at he ⊢
  exact he

omit [Fact p.Prime] in
theorem root_sq (p : ℕ) : root p^2 = (p:ℂ) := by
  unfold root
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p)

omit [Fact p.Prime] in
theorem root_real (p : ℕ) : conj (root p) = root p := Complex.conj_ofReal _

theorem angle_unit (hp : 3 < p) (h : Cubic χ) : angle χ * conj (angle χ) = 1 := by
  have h₂ : (2:ZMod p) ≠ 0 := by exact_mod_cast cast_nonzero (p:=p) (i:=2) (by decide) (by omega)
  rw [angle,map_div₀,map_neg,map_mul,starRingEnd_self_apply,root_real,div_mul_div_comm,
    ← pow_two,root_sq,neg_mul_neg,mul_mul_mul_comm,jacobi_norm h,conj_chi h,← pow_succ,
    h.1 _ h₂,mul_one,div_self (by exact_mod_cast (show p≠0 by omega))]

theorem norm_angle (hp : 3 < p) (h : Cubic χ) : ‖angle χ‖ = 1 := by
  have he := angle_unit hp h
  rw [mul_comm,← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm] at he
  have hh : ‖angle χ‖^2 = 1 := by exact_mod_cast he
  nlinarith [norm_nonneg (angle χ)]

theorem angles (hp : 3 < p) (h : Cubic χ) :
    let g := angle χ
    let e := χ 3
    (trace (0:ZMod p) (-27) : ℂ) / root p = g+g⁻¹ ∧
    (trace (0:ZMod p) (-2187) : ℂ) / root p = g*e+(g*e)⁻¹ := by
  have h₂ : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  have h₃ : (3:ZMod p) ≠ 0 := neg_ne_zero.mp (minus_three h).1
  have he := cm_trace h₂ h (one_ne_zero : (1:ZMod p) ≠ 0)
  have hg := cm_trace h₂ h (pow_ne_zero 2 h₃)
  rw [one_pow,mul_one,mul_one] at he
  rw [show (-27:ZMod p)*(3^2)^2 = -2187 by ring,map_mul χ,map_pow,map_mul (conj : ℂ →+* ℂ),
    map_pow,conj_chi h 3,fourth h] at hg
  have hi : (angle χ)⁻¹ = conj (angle χ) := Complex.inv_eq_conj (norm_angle hp h)
  have hn : ‖χ 3‖ = 1 := by
    have ht := congrArg norm (h.1 3 h₃)
    rw [norm_pow,norm_one] at ht
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective
      (show ‖χ 3‖^3 = (1:ℝ)^3 by rw [ht,one_pow])
  dsimp only
  rw [he,hg,hi,Complex.inv_eq_conj (show ‖angle χ * χ 3‖ = 1 by rw [norm_mul,norm_angle hp h,hn,one_mul])]
  unfold angle
  simp only [map_mul,map_div₀,map_neg,root_real]
  constructor <;> ring

end
end
end CubicQuadruplets
