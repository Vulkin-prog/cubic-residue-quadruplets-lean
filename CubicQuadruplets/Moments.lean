module

public import CubicQuadruplets.Twist
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! # The three rows of moments, with the appropriate denominators -/
namespace CubicQuadruplets
open Filter Finset
open scoped Topology
noncomputable section
@[expose] public section

variable {α : Type}

/-- Select the actual finite stratum at each cutoff. -/
def select (S : ℝ → Finset α) (η : α → ℂ) (b : Bool) (X : ℝ) :=
  (S X).filter (fun p => decide (η p=1)=b)

/-- The corrected numerator in the two regimes, after division by the square root. -/
def Regimes (S : ℝ → Finset α) (g η x y z D : α → ℂ) :=
  ∀ X, ∀ p ∈ S X, D p = if η p=1 then form (-4) (-2) g x y z p
    else form 2 1 (fun q => g q * η q) x y z p

variable {S : ℝ → Finset α} {g x y z D η : α → ℂ}

theorem walk_row {r : ℕ} (hr : r ≤ 4) :
    walk (-4) (-2) r 0 0 0 0 = row true r ∧ walk 2 1 r 0 0 0 0 = row false r := by
  obtain ⟨hl,hu⟩ := walk_values
  have he := congrArg (fun l : List ℤ => l[r]?) hl
  have hf := congrArg (fun l : List ℤ => l[r]?) hu
  simp only [List.getElem?_map,List.getElem?_range,show r<5 by omega,
    Option.map_some] at he hf
  interval_cases r <;> simp [row] at he hf ⊢ <;> exact ⟨he,hf⟩

theorem weighted_moment (ht : Twisted S g η x y z) (hg : ∀ X, ∀ p ∈ S X, g p ≠ 0)
    (hη : ∀ X, ∀ p ∈ S X, η p^3=1) (hD : Regimes S g η x y z D)
    (b : Bool) (r : ℕ) (hr : r ≤ 4) :
    HasMean S (fun p => stratum η b p * D p^r) ((row b r : ℂ)*mass b) := by
  cases b
  · have he := twist_select (twist_shift ht hη) hη false
    apply (moment_of_functional he (fun X p hp => mul_ne_zero (hg X p hp)
      (cube_nonzero (hη X p hp))) 2 1 r hr).change
    · intro X p hp
      rw [hD X p hp]
      by_cases h : η p=1 <;> simp [stratum,h]
    · rw [(walk_row hr).2]
  · have he := twist_select ht hη true
    apply (moment_of_functional he hg (-4) (-2) r hr).change
    · intro X p hp
      rw [hD X p hp]
      by_cases h : η p=1 <;> simp [stratum,h]
    · rw [(walk_row hr).1]

theorem class_mass (ht : Twisted S g η x y z) (hη : ∀ X, ∀ p ∈ S X, η p^3=1) (b : Bool) :
    HasMean S (stratum η b) (mass b) := by
  simpa [tensor,symmTrace] using twist_select ht hη b 0 0 0 0 (by decide)

theorem mean_ratio (S : ℝ → Finset α) (η D : α → ℂ) (b : Bool) (X : ℝ) :
    mean S (fun p => stratum η b p * D p) X / mean S (stratum η b) X =
      mean (select S η b) D X := by
  by_cases hh : (S X).card = 0
  · have h0 := card_eq_zero.mp hh
    simp [mean,select,h0]
  have hn : ((S X).card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh
  unfold mean
  rw [div_div_div_cancel_right₀ hn]
  simp only [stratum,select,ite_mul,one_mul,zero_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- Every average uses its own stratum's cardinality. -/
theorem conditional_moments (ht : Twisted S g η x y z) (hg : ∀ X, ∀ p ∈ S X, g p ≠ 0)
    (hη : ∀ X, ∀ p ∈ S X, η p^3=1) (hD : Regimes S g η x y z D)
    (b : Bool) (r : ℕ) (hr : r ≤ 4) :
    HasMean (select S η b) (fun p => D p^r) (row b r) := by
  have hn : mass b ≠ 0 := by cases b <;> norm_num [mass]
  have ht' := Tendsto.div (weighted_moment ht hg hη hD b r hr) (class_mass ht hη b) hn
  rw [mul_div_cancel_right₀ _ hn] at ht'
  unfold HasMean
  have hh : mean S (fun p => stratum η b p * D p ^ r) / mean S (stratum η b) =
      mean (select S η b) (fun p => D p^r) := funext (mean_ratio S η _ b)
  rwa [hh] at ht'

/-- The mixture uses weights one third and two thirds. -/
theorem population_moments (ht : Twisted S g η x y z) (hg : ∀ X, ∀ p ∈ S X, g p ≠ 0)
    (hη : ∀ X, ∀ p ∈ S X, η p^3=1) (hD : Regimes S g η x y z D)
    (r : ℕ) (hr : r ≤ 4) : HasMean S (fun p => D p^r) (combined r) := by
  apply ((weighted_moment ht hg hη hD true r hr).add (weighted_moment ht hg hη hD false r hr)).change
  · intro X p _
    by_cases h : η p=1 <;> simp [stratum,h]
  · interval_cases r <;> norm_num [row,combined,mass]

end
end
end CubicQuadruplets
