module

public import CubicQuadruplets.Chebyshev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The mixed character sum by elementary transport

At u=1 the Chebyshev factorization loses the factor L(3).
At x=-1 the split parametrization loses L(-1). They agree because
-3 is a nonzero square, so the two corrections cancel.
-/
namespace CubicQuadruplets
open Finset
noncomputable section
@[expose] public section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {χ : F →*₀ ℂ}

/-- The mixed cubic and quadratic character sum in Section 2. -/
def mixed (χ : F →*₀ ℂ) (A : F) := ∑ x, χ x * L (x^2+A*x+1)

theorem loss_three (A : F) :
    ∑ u, L ((u+2)*(P u+A)) =
      (∑ u, L ((P u+2)*(P u+A))) + L (3:F)*L (A-2) := by
  have he (u : F) : L ((u+2)*(P u+A)) =
      L ((P u+2)*(P u+A)) + if u=1 then L (3:F)*L (A-2) else 0 := by
    by_cases hu : u=1
    · subst u
      rw [ite_eq_left rfl,show P (1:F)= -2 by unfold P;ring,neg_add_cancel,zero_mul,L_zero,zero_add,
        show (1:F)+2=3 by ring,show -2+A=A-2 by ring,L_mul]
    rw [ite_eq_right hu,add_zero,show (P u+2)*(P u+A)=(u-1)^2*((u+2)*(P u+A)) by
      unfold P;ring,L_dilate (sub_ne_zero.mpr hu)]
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using
    sum_congr (s₁:=univ) rfl fun u _ => he u

theorem loss_one (h : Cubic χ) (A : F) :
    mixed χ A = (∑ x, χ x * L ((q x+2)*(q x+A))) + L (-1:F)*L (A-2) := by
  have he (x : F) : χ x * L (x^2+A*x+1) =
      χ x * L ((q x+2)*(q x+A)) + if x= -1 then L (-1:F)*L (A-2) else 0 := by
    by_cases hx : x= -1
    · subst x
      rw [ite_eq_left rfl,even_chi h,map_one,one_mul,one_mul,show q (-1:F) = -2 by
        simp [q];ring,neg_add_cancel,zero_mul,L_zero,zero_add,← L_mul]
      congr 1
      ring
    rw [ite_eq_right hx,add_zero]
    by_cases h0 : x=0
    · simp [h0]
    have hn : x+1 ≠ 0 := mt eq_neg_of_add_eq_zero_left hx
    have hu : (x+1)^2*(x^2+A*x+1) = x^2*((q x+2)*(q x+A)) := by
      unfold q
      field_simp
      ring
    rw [← L_dilate hn (x^2+A*x+1),hu,L_dilate h0]
  unfold mixed
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using
    sum_congr (s₁:=univ) rfl fun x _ => he x

theorem quartic_mixed (h₂ : ringChar F ≠ 2) (h : Cubic χ) {A : F} (hA : A ≠ 2) :
    (∑ u, L ((u+2)*(P u+A))) + 1 = mixed χ A := by
  have h3 : L (3:F) = L (-1:F) := by
    obtain ⟨hn,hs⟩ := minus_three h
    rw [show (3:F) = -1*(-3) by ring,L_mul,L_square hn hs,mul_one]
  rw [loss_three,transport h₂ h (fun u => L ((u+2)*(u+A))),L_cross h₂ hA.symm,
      loss_one h,h3]
  ring

/-- Rational substitution including the missing finite point and infinity. -/
theorem quartic_trace (h₂ : ringChar F ≠ 2) {A : F} (hA : A ≠ 2) :
    -(t A : ℂ) = (∑ u, L ((u+2)*(P u+A))) + 1 := by
  have hn := sub_ne_zero.mpr hA
  let f (x : F) := x^3+ (-(6*A+15))*x+(A^2+14*A+22)
  let e := (Equiv.addRight (2:F)).trans ((Equiv.inv F).trans
    ((Equiv.mulLeft₀ (A-2) hn).trans (Equiv.addRight 3)))
  have he (u : F) : L ((u+2)*(P u+A)) + (if u+2=0 then 1 else 0) = L (f (e u)) := by
    change _ = L (f ((A-2)*(u+2)⁻¹ + 3))
    by_cases hu : u+2=0
    · rw [ite_eq_left hu,hu,zero_mul,L_zero,zero_add,inv_zero,mul_zero,zero_add,
          show f 3 = (A-2)^2 by unfold f;ring,L_sq hn]
    rw [ite_eq_right hu,add_zero,← L_dilate (mul_ne_zero hn (pow_ne_zero 2 (inv_ne_zero hu)))
      ((u+2)*(P u+A))]
    congr 1
    unfold f P
    field_simp
    ring
  have hi := Fintype.sum_equiv e _ (fun x => L (f x)) he
  rw [sum_add_distrib,single_pole] at hi
  rw [t,trace_sum h₂,neg_neg]
  exact hi.symm

/-- The four-position mixed sum directly equals minus the Weierstrass trace. -/
theorem mixed_trace (h₂ : ringChar F ≠ 2) (h : Cubic χ) {A : F} (hA : A ≠ 2) :
    mixed χ A = -(t A : ℂ) :=
  (quartic_mixed h₂ h hA).symm.trans (quartic_trace h₂ hA).symm

theorem opposite_trace (h₂ : ringChar F ≠ 2) (h : Cubic χ) {A : F}
    (hA : A ≠ 2) (hA' : A ≠ -2) : t A = t (-A) := by
  have he : mixed χ A = mixed χ (-A) := by
    apply Fintype.sum_equiv (Equiv.neg F)
    intro x
    simp [even_chi h]
  rw [mixed_trace h₂ h hA,mixed_trace h₂ h (fun e => hA' (neg_eq_iff_eq_neg.mp e))] at he
  exact_mod_cast neg_injective he

end
end
end CubicQuadruplets
