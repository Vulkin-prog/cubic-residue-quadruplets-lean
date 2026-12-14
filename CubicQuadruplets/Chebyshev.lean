module

public import CubicQuadruplets.Mobius
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An elementary replacement for the degree-three isogeny

For a field admitting a cubic character, P(u)=u³−3u permutes the
nonsplit values of x+x⁻¹. Combining this permutation with the split
fibres transports any test function across P.
-/
namespace CubicQuadruplets
open Finset
@[expose] public section

variable {F : Type} [Field F]

theorem semiconjugacy (x : F) : P (q x) = q (x^3) := by
  by_cases hx : x=0
  · simp [hx,q,P]
  unfold P q
  field_simp
  ring

theorem discr (u : F) : P u^2 - 4 = (u^2-4)*(u^2-1)^2 := by unfold P; ring

theorem nonsplit_map (h3 : IsSquare (-3:F)) {u : F} (h : ¬ IsSquare (u^2-4)) :
    ¬ IsSquare (P u^2-4) := by
  have hn : u^2 - 1 ≠ 0 := by
    intro he
    apply h
    rwa [sub_eq_zero.mp he,show (1:F)-4 = -3 by ring]
  rw [discr]
  intro hs
  have he := hs.div (IsSquare.sq (u^2-1))
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)] at he
  exact h he

theorem nonsplit_inj (h₃ : (-3:F) ≠ 0) (h3 : IsSquare (-3:F)) {u v : F}
    (hu : ¬ IsSquare (u^2-4)) (he : P u = P v) : u=v := by
  by_contra hn
  have hv : u^2+u*v+v^2-3=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [mul_zero]
    unfold P at he
    linear_combination he
  have hd : (u+2*v)^2 = (u^2-4)*(-3) := by linear_combination 4*hv
  have hs := (IsSquare.sq (u+2*v)).div h3
  rw [hd,mul_div_cancel_right₀ _ h₃] at hs
  exact hu hs

variable [Fintype F] [DecidableEq F] {χ : F →*₀ ℂ}

/-- P preserves the measure complementary to the split quadratic fibres.
Each nonsplit value has weight two. The two ramified values have weight one. -/
theorem complementary (h : Cubic χ) (f : F → ℂ) :
    ∑ u, (1-L (u^2-4))*f (P u) = ∑ u, (1-L (u^2-4))*f u := by
  classical
  obtain ⟨h₃,h3⟩ := minus_three h
  let σ : F → F := fun u => if IsSquare (u^2-4) then u else P u
  have hinj : Function.Injective σ := by
    intro u v
    unfold σ
    split <;> rename_i hu <;> split <;> rename_i hv <;> intro he
    · exact he
    · exact (nonsplit_map h3 hv (he ▸ hu)).elim
    · exact (nonsplit_map h3 hu (he.symm ▸ hv)).elim
    · exact nonsplit_inj h₃ h3 hu he
  apply Fintype.sum_equiv (Equiv.ofBijective σ (⟨hinj,Finite.surjective_of_injective hinj⟩))
  intro u
  change _ = (1-L ((σ u)^2-4))*f (σ u)
  by_cases hu : IsSquare (u^2-4)
  · rw [show σ u = u from ite_eq_left hu]
    by_cases hz : u^2-4=0
    · have hp : P u = u := by unfold P; linear_combination u*hz
      rw [hp]
    rw [L_square hz hu,sub_self,zero_mul,zero_mul]
  · rw [show σ u = P u from ite_eq_right hu,L_nonsquare hu,L_nonsquare (nonsplit_map h3 hu)]

/-- The convention at zero contributes one extra f(0). -/
theorem split_sum (h₂ : ringChar F ≠ 2) (f : F → ℂ) :
    ∑ x, f (q x) = f 0 + ∑ u, (1+L (u^2-4))*f u := by
  have he (u : F) : (#{x : F | q x = u} : ℂ) =
      (if u=0 then 1 else 0) + (1+L (u^2-4)) := by
    have hc := quadratic_count h₂ (1:F) (-u) 1 one_ne_zero
    rw [neg_sq,mul_one,mul_one] at hc
    rw [← hc]

    have hv (x : F) :
        (if q x = u then (1:ℂ) else 0) =
        (if x=0 then (if u=0 then 1 else 0) else 0) +
        (if 1*x^2+-u*x+1=0 then 1 else 0) := by
      by_cases hx : x=0
      · simp [hx,q,eq_comm]
      rw [ite_eq_right hx,zero_add]
      have hiff : q x = u ↔ 1*x^2+-u*x+1=0 := by
        rw [← sub_eq_zero,← mul_eq_zero_iff_left hx]
        unfold q
        rw [show x*(x+x⁻¹-u)=1*x^2+-u*x+1 by field_simp;ring]
      simp only [hiff]
    have hh := sum_congr (s₁:=univ) rfl fun x _ => hv x
    simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_boole] using hh
  rw [fibre_sum q]
  simp_rw [he,add_mul,ite_mul,one_mul,zero_mul]
  simp [sum_add_distrib]

/-- The elementary finite-field transport identity, for arbitrary test functions. -/
theorem transport (h₂ : ringChar F ≠ 2) (h : Cubic χ) (f : F → ℂ) :
    ∑ u, f (P u) = (∑ t, f t) + ∑ x, χ x * f (q x) := by
  have inv : ∑ x, χ x^2 * f (q x) = ∑ x, χ x * f (q x) := by
    apply Fintype.sum_equiv (Equiv.inv F)
    intro x
    change _ = χ x⁻¹ * f (q x⁻¹)
    rw [inv_chi h,show q x⁻¹ = q x by simp [q,add_comm]]
  have ha := split_sum h₂ (fun u => f (P u))
  have hb := split_sum h₂ f
  have hc := complementary h f
  have hd := cube_sum h (fun u => f (q u))
  simp only [semiconjugacy,show P (0:F) = 0 by simp [P],add_mul,sub_mul,one_mul,
    sum_add_distrib,sum_sub_distrib,inv] at ha hb hc hd
  linear_combination (-ha + hb + hc + hd) / 2

end
end CubicQuadruplets
