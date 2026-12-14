module

public import CubicQuadruplets.Angle
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # From paired observations to rational primes -/
namespace CubicQuadruplets
open Filter Finset
open scoped Topology ComplexConjugate
public section

variable {χ : Family}

theorem mem_primes (p : Admissible) (X : ℝ) :
    p ∈ primes X ↔ X ≤ (p.val:ℝ) ∧ (p.val:ℝ) < 2*X := by
  simp only [primes,mem_filter,mem_subtype,mem_range,Nat.lt_ceil,and_comm]

theorem family_exists : ∃ χ : Family, ∀ p : Admissible, Cubic (χ p) := by
  have he (p : Admissible) := exists_cubic p.property.2.2
  exact ⟨fun p => (he p).choose,fun p => (he p).choose_spec⟩

theorem orient_cubic (h : ∀ p, Cubic (χ p)) (s : Admissible × Bool) : Cubic (oriented χ s) := by
  rcases s with ⟨p,b⟩
  cases b
  · have he (x : ZMod p.val) : oriented χ (p,false) x = conj (χ p x) := rfl
    constructor
    · intro x hx
      rw [he,← map_pow,(h p).1 x hx,map_one]
    obtain ⟨x,hx,hx'⟩ := (h p).2
    exact ⟨x,hx,by rw [he];intro hu;apply hx';simpa using congrArg (conj : ℂ → ℂ) hu⟩
  · exact h p

theorem eta_cube (h : ∀ p, Cubic (χ p)) (s : Admissible × Bool) :
    eta χ s ^ 3 = 1 ∧ (eta χ s = 1 ↔ ∃ z : ZMod s.1.val, z^3=3) := by
  have he := orient_cubic h s
  have hn := neg_ne_zero.mp (minus_three he).1
  exact ⟨he.1 _ hn,cube_iff he _ hn⟩

theorem paired_regimes (h : ∀ p, Cubic (χ p)) :
    Regimes places (gamma χ) (eta χ) (coord (-99) 414) (coord (-21) 37)
      (coord (-2835) 58158) (fun s => fluctuation χ true s.1) := by
  intro X s _
  have hs := orient_cubic h s
  have hp := s.1.property.2.1
  have hc := conditional hp hs
  obtain ⟨he,hf⟩ := angles hp hs
  obtain ⟨hw,hb⟩ := orientation (h s.1) hs
  have hn := (eta_cube h s).2
  dsimp only [fluctuation]
  rw [hw,hb]
  simp only [form,coord,gamma,eta,Int.cast_neg,Int.cast_ofNat,ite_true]
  by_cases hu : oriented χ s 3=1
  · rw [ite_eq_left hu,← he]
    rw [ite_eq_left (hn.mp hu)] at hc
    have hh := congrArg (Int.cast : ℤ → ℂ) hc
    push_cast at hh
    rw [hh]
    ring
  · rw [ite_eq_right hu,← hf]
    rw [ite_eq_right (mt hn.mpr hu)] at hc
    have hh := congrArg (Int.cast : ℤ → ℂ) hc
    push_cast at hh
    rw [hh]
    ring

theorem paired_select (h : ∀ p, Cubic (χ p)) (b : Bool) (X : ℝ) :
    select places (eta χ) b X = primeClass b X ×ˢ (univ : Finset Bool) := by
  ext s
  simp only [select,places,mem_filter,mem_product,primeClass,mem_univ,and_true,(eta_cube h s).2]

theorem forget_pair {α : Type} {S : ℝ → Finset α} {T : ℝ → Finset (α × Bool)} {f : α → ℂ}
    {v : ℂ} (ht : ∀ X, T X = S X ×ˢ (univ : Finset Bool))
    (hf : HasMean T (fun s => f s.1) v) : HasMean S f v := by
  have he : mean T (fun s => f s.1) = mean S f := by
    funext X
    rw [mean,mean,ht,sum_product,card_product,card_univ,Fintype.card_bool]
    simp only [Fintype.sum_bool, sum_add_distrib,Nat.cast_mul,Nat.cast_ofNat]
    rw [← two_mul,mul_comm (↑(S X).card : ℂ),mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]
  unfold HasMean at *
  rwa [he] at hf

/-- Relative cardinalities of the two populations in Theorem 1.2. -/
theorem density_rows (h : ∀ p, Cubic (χ p)) (ht : PrimeTwists χ) (b : Bool) :
    Tendsto (fun X => ((primeClass b X).card:ℂ)/(primes X).card) atTop (𝓝 (mass b)) := by
  have hs := class_mass ht (fun _ s _ => (eta_cube h s).1) b
  have he : mean places (stratum (eta χ) b) =
      fun X => ((primeClass b X).card:ℂ)/(primes X).card := by
    funext X
    rw [mean]
    simp only [stratum,sum_boole]
    change ((select places (eta χ) b X).card:ℂ)/(places X).card = _
    rw [paired_select h,places,card_product,card_product,card_univ,Fintype.card_bool]
    push_cast
    rw [mul_div_mul_right _ _ (by norm_num : (2:ℂ) ≠ 0)]
  unfold HasMean at hs
  rwa [he] at hs

/-- The corrected moment rows on rational primes, conditional only on the specified twists. -/
theorem corrected_rows (h : ∀ p, Cubic (χ p)) (ht : PrimeTwists χ)
    (r : ℕ) (hr : r ≤ 4) :
    HasMean primes (fun p => fluctuation χ true p ^ r) (combined r) ∧
    ∀ b : Bool, HasMean (primeClass b) (fun p => fluctuation χ true p ^ r) (row b r) := by
  have hg (X : ℝ) (s) (_ : s ∈ places X) : gamma χ s ≠ 0 := by
    have hu := angle_unit s.1.property.2.1 (orient_cubic h s)
    intro e
    unfold gamma at e
    rw [e,zero_mul] at hu
    exact zero_ne_one hu
  have he : ∀ X, ∀ s ∈ places X, eta χ s^3=1 := fun _ s _ => (eta_cube h s).1
  constructor
  · exact forget_pair (T:=places) (fun _ => rfl) (population_moments ht hg he (paired_regimes h) r hr)
  intro b
  exact forget_pair (paired_select h b) (conditional_moments ht hg he (paired_regimes h) b r hr)

end
end CubicQuadruplets
