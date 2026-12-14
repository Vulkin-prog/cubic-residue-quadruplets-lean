module

public import CubicQuadruplets.PrimeLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the logarithmic weight on a dyadic interval -/
namespace CubicQuadruplets
open Filter Finset
open scoped Topology
noncomputable section
@[expose] public section

variable {α : Type}

/-- Auxiliary average with the normalized logarithmic weight. -/
def scaledMean (S : ℝ → Finset α) (N : α → ℝ) (f : α → ℂ) (X : ℝ) :=
  mean S (fun p => (Real.log (N p) : ℂ)*f p/(Real.log X:ℂ)) X

variable {S : ℝ → Finset α} {N : α → ℝ} {f : α → ℂ}

theorem log_error (hd : ∀ X, ∀ p ∈ S X, X ≤ N p ∧ N p ≤ 2*X)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ X, ∀ p ∈ S X, ‖f p‖ ≤ B) :
    Tendsto (scaledMean S N f - mean S f) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (Real.tendsto_log_atTop.const_div_atTop (Real.log 2 * B))
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  have hx0 : 0 < X := by linarith
  have hl := Real.log_pos hx
  have hl₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [Pi.sub_apply,scaledMean,← mean_sub]
  apply mean_bound _ _ _ _ (by positivity)
  intro p hp
  obtain ⟨hlp,hup⟩ := hd X p hp
  have h0 := Real.log_le_log hx0 hlp
  have h1 := Real.log_le_log (hx0.trans_le hlp) hup
  rw [Real.log_mul (by norm_num) hx0.ne'] at h1
  have hn : (Real.log X:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [show (Real.log (N p):ℂ)*f p/Real.log X-f p =
      ((Real.log (N p)-Real.log X:ℝ):ℂ)*f p/Real.log X by push_cast;field_simp,
    norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h0),
    Complex.norm_real,Real.norm_of_nonneg hl.le]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (by linarith) (hf X p hp) (norm_nonneg _) hl₂.le) hl.le

/-- Only a dyadic weighted prime number theorem for this particular observable
and the constant mode is required. -/
theorem remove_log (hd : ∀ X, ∀ p ∈ S X, X ≤ N p ∧ N p ≤ 2*X)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ X, ∀ p ∈ S X, ‖f p‖ ≤ B)
    {c : ℂ} (ht : Tendsto (logSum S N f) atTop (𝓝 c))
    (h1 : Tendsto (logSum S N (fun _ => 1)) atTop (𝓝 1)) : HasMean S f c := by
  have hn := h1.eventually_ne (one_ne_zero : (1:ℂ) ≠ 0)
  have he : Tendsto (mean S (fun _ => 1)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn] with X hx
    have hc : (S X).card ≠ 0 := by
      intro h
      simp [logSum,card_eq_zero.mp h] at hx
    simp [mean,hc]
  have hw : Tendsto (scaledMean S N (fun _ => 1)) atTop (𝓝 1) := by
    have hp := log_error (f:=fun _ => 1) hd (by norm_num : (0:ℝ)≤1) (by simp)
    simpa using hp.add he
  have hv : Tendsto (scaledMean S N f) atTop (𝓝 c) := by
    have hp := (ht.div h1 one_ne_zero).mul hw
    rw [div_one,mul_one] at hp
    apply hp.congr'
    filter_upwards [hn,eventually_gt_atTop (1:ℝ)] with X hx hx'
    have hX : (X:ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by linarith)
    rw [Pi.div_apply]
    have hn' : (∑ p ∈ S X, (Real.log (N p):ℂ)*1) ≠ 0 := by
      intro h
      simp only [logSum,h,zero_div,ne_eq,not_true_eq_false] at hx
    simp only [mul_one] at hn'
    unfold logSum scaledMean mean
    rw [div_div_div_cancel_right₀ hX,← sum_div,← sum_div]
    simp only [div_eq_mul_inv]
    field_simp
  have hu := hv.sub (log_error hd hb hf)
  rw [sub_zero] at hu
  unfold HasMean
  exact hu.congr' (Eventually.of_forall fun X => by simp)

end
end
end CubicQuadruplets
