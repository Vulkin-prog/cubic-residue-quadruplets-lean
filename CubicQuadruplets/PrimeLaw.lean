module

public import CubicQuadruplets.FourthBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The four moments on the three specified prime populations -/
namespace CubicQuadruplets
open Filter Finset
open scoped Topology ComplexConjugate
public section

variable {χ : Family}

theorem prime_gap (χ : Family) (X : ℝ) (hx : 1 ≤ X) {p : Admissible} (hp : p ∈ primes X) :
    ‖fluctuation χ false p - fluctuation χ true p‖ ≤ 62/Real.sqrt X := by
  have hpX := ((mem_primes p X).mp hp).1
  have hm : correction (χ p) ≤ 62 := by unfold correction;split_ifs <;> decide
  have h0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have he : fluctuation χ false p - fluctuation χ true p =
      -(correction (χ p):ℂ)/root p.val := by simp [fluctuation];ring
  rw [he,norm_div,norm_neg,Complex.norm_natCast,root,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div₀ (by norm_num) (by exact_mod_cast hm) h0 (Real.sqrt_le_sqrt hpX)

theorem shift_primes {T : ℝ → Finset Admissible} {m : ℕ → ℤ}
    (hs : ∀ X, T X ⊆ primes X)
    (ht : ∀ r : ℕ, r ≤ 4 → HasMean T (fun p => fluctuation χ true p^r) (m r))
    (correct : Bool) (r : ℕ) (hr : r ≤ 4) :
    HasMean T (fun p => fluctuation χ correct p^r) (m r) := by
  cases correct with
  | true => exact ht r hr
  | false =>
    apply fourth_transfer _ (ht 4 (by decide)) (Real.tendsto_sqrt_atTop.const_div_atTop 62)
      (fun X => by positivity) _ r hr (ht r hr)
    · intro p
      simp only [fluctuation,ite_true,map_div₀,map_add,map_natCast,map_sub,map_mul,map_ofNat,root_real]
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with X hx
      exact fun _ hp => prime_gap χ X hx (hs X hp)

/-- Theorem 1.2 with the analytic input isolated. Both conventions and every
moment from zero through four are covered with the actual prime counts. -/
theorem prime_moments (h : ∀ p, Cubic (χ p)) (ht : PrimeTwists χ)
    (correct : Bool) (r : ℕ) (hr : r ≤ 4) :
    HasMean primes (fun p => fluctuation χ correct p ^ r) (combined r) ∧
    ∀ b : Bool, HasMean (primeClass b) (fun p => fluctuation χ correct p ^ r) (row b r) := by
  constructor
  · exact shift_primes (m:=combined) (fun _ => Subset.rfl)
      (fun n hn => (corrected_rows h ht n hn).1) correct r hr
  intro b
  exact shift_primes (m:=row b) (fun _ => filter_subset _ _)
    (fun n hn => (corrected_rows h ht n hn).2 b) correct r hr

end
end CubicQuadruplets
