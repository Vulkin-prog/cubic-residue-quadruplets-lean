module

public import CubicQuadruplets.Moments
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing a uniformly small centring correction -/
namespace CubicQuadruplets
open Filter Finset
open scoped Topology
public section

variable {α : Type}

theorem power_error (a b : ℂ) (C ε : ℝ) (hC : 1 ≤ C) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C)
    (he : ‖a-b‖ ≤ ε) (r : ℕ) : ‖a^r - b^r‖ ≤ r * C^r * ε := by
  have h0 := (norm_nonneg _).trans he
  have h1 := (norm_nonneg _).trans ha
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show a^(r+1)-b^(r+1) = a*(a^r-b^r)+(a-b)*b^r by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow]
    refine (add_le_add (mul_le_mul ha ih (norm_nonneg _) h1)
      (mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) hb r) (by positivity) h0)).trans ?_
    push_cast
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hC (show 0 ≤ ε*C^r by positivity)]

theorem mean_bound (S : ℝ → Finset α) (f : α → ℂ) (X ε : ℝ) (hε : 0 ≤ ε)
    (he : ∀ p ∈ S X, ‖f p‖ ≤ ε) : ‖mean S f X‖ ≤ ε := by
  by_cases hn : (S X).card = 0
  · simpa [mean,hn]
  rw [mean,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

/-- Every fixed power is stable under uniformly vanishing perturbations on bounded samples. -/
theorem remove_correction {S : ℝ → Finset α} {D Y : α → ℂ} {m : ℂ} (r : ℕ)
    (hm : HasMean S (fun p => D p ^ r) m) (C : ℝ) (hc : 1 ≤ C)
    (hb : ∀ X, 1 ≤ X → ∀ p ∈ S X, ‖D p‖ ≤ C ∧ ‖Y p‖ ≤ C ∧ ‖Y p-D p‖ ≤ 62/Real.sqrt X) :
    HasMean S (fun p => Y p ^ r) m := by
  have hC : 0 ≤ C := by linarith
  have he : HasMean S (fun p => Y p ^ r - D p ^ r) 0 := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (Real.tendsto_sqrt_atTop.const_div_atTop (r*C^r*62))
    filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
    apply mean_bound _ _ _ _ (by positivity)
    intro p hp
    obtain ⟨hd,hy,hdy⟩ := hb X hX p hp
    rw [mul_div_assoc]
    exact power_error _ _ _ _ hc hy hd hdy r
  apply (he.add hm).change
  · intros;ring
  · simp

end
end CubicQuadruplets
