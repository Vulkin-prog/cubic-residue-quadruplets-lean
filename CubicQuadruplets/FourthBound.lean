module

public import CubicQuadruplets.PrimeSteps
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the correction using the fourth moment itself

No pointwise Hasse bound is required for this step. Convergence of
the fourth moment controls the average error in all four powers.
-/
namespace CubicQuadruplets
open Filter Finset
open scoped Topology ComplexConjugate
public section

variable {α : Type}

theorem pointwise_error {a b : ℂ} {ε : ℝ} (he : ‖a-b‖ ≤ ε) (hε : ε ≤ 1) {r : ℕ} (hr : r ≤ 4) :
    ‖a^r-b^r‖ ≤ (64*ε)*(1+‖b‖^4) := by
  have hn := (norm_nonneg _).trans he
  have hc : 1 ≤ ‖b‖+1 := by exact le_add_of_nonneg_left (norm_nonneg _)
  have ha : ‖a‖ ≤ ‖b‖+1 := by
    have hh := norm_add_le (a-b) b
    rw [sub_add_cancel] at hh
    linarith
  apply (power_error _ _ _ _ hc ha (by linarith) he r).trans
  have h₁ : (‖b‖+1)^r ≤ (‖b‖+1)^4 := pow_le_pow_right₀ hc hr
  have h₂ : (‖b‖+1)^4 ≤ 16*(1+‖b‖^4) := by
    rcases le_total ‖b‖ 1 with hu|hu
    · have h3 := pow_le_pow_left₀ (by positivity) (show ‖b‖+1 ≤ 2 by linarith) 4
      nlinarith [show 0 ≤ ‖b‖^4 by positivity]
    · have h3 := pow_le_pow_left₀ (by positivity) (show ‖b‖+1 ≤ 2*‖b‖ by linarith) 4
      nlinarith
  have h₃ : (r:ℝ) ≤ 4 := by exact_mod_cast hr
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h₃ (h₁.trans h₂) (by positivity) (by norm_num)) hn).trans
  exact le_of_eq (by ring)

theorem real_four {b : ℂ} (hb : conj b=b) : ((‖b‖^4:ℝ):ℂ) = b^4 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.sq_norm,Complex.ofReal_pow,
    Complex.normSq_eq_conj_mul_self,hb]
  ring

theorem summed_error {D Y : α → ℂ} {ε : ℝ} (s : Finset α)
    (hd : ∀ p, conj (D p)=D p) (he : ∀ p ∈ s, ‖Y p-D p‖ ≤ ε) (h₁ : ε ≤ 1)
    {r : ℕ} (hr : r ≤ 4) :
    ‖∑ p ∈ s, (Y p^r-D p^r)‖ ≤ (64*ε)*(s.card+‖∑ p ∈ s, D p^4‖) := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun p hp => pointwise_error (he p hp) h₁ hr)).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  have hu : ∑ p ∈ s, D p^4 = ((∑ p ∈ s, ‖D p‖^4:ℝ):ℂ) := by simp only [Complex.ofReal_sum,real_four (hd _)]
  rw [hu,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

/-- A uniform perturbation tending to zero preserves the first four moments
of a real observable with convergent fourth moment. -/
theorem fourth_transfer {S : ℝ → Finset α} {D Y : α → ℂ} {v m : ℂ} {ε : ℝ → ℝ}
    (hd : ∀ p, conj (D p)=D p) (h4 : HasMean S (fun p => D p^4) m)
    (hε : Tendsto ε atTop (𝓝 0)) (hn : ∀ X, 0 ≤ ε X)
    (he : ∀ᶠ X in atTop, ∀ p ∈ S X, ‖Y p-D p‖ ≤ ε X)
    (r : ℕ) (hr : r ≤ 4) (hv : HasMean S (fun p => D p^r) v) :
    HasMean S (fun p => Y p^r) v := by
  have hf : Tendsto (fun X => (64*ε X)*(1+‖mean S (fun p => D p^4) X‖)) atTop (𝓝 0) := by
    have hl := (hε.const_mul (64:ℝ)).mul ((Tendsto.norm h4).const_add 1)
    simpa using hl
  have hl : HasMean S (fun p => Y p^r-D p^r) 0 := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hf
    filter_upwards [he,hε.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with X hx h1
    have hp := summed_error (S X) hd hx (le_of_lt h1) hr
    simp only [mean,norm_div,Complex.norm_natCast]
    by_cases hz : (S X).card = 0
    · rw [hz,Nat.cast_zero,div_zero,div_zero,add_zero,mul_one]
      exact mul_nonneg (by norm_num) (hn X)
    have hc : 0 < ((S X).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [div_le_iff₀ hc,mul_assoc (64*_),add_mul,div_mul_cancel₀ _ hc.ne',one_mul]
    exact hp
  apply (hl.add hv).change
  · intros;ring
  · simp

end
end CubicQuadruplets
