module

public import CubicQuadruplets

/-! # Proofs of the advertised statements -/

open Finset Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace CubicQuadruplets
@[expose] public section
variable {F α : Type} [Field F] [Fintype F] [DecidableEq F] {χ : F →*₀ ℂ} {a b c d : F}
variable {p : ℕ} [Fact p.Prime] {ψ : ZMod p →*₀ ℂ}

/-- Every admissible prime supports a genuine cubic character. -/
theorem Results.exists_cubic (hp : 3 ∣ p-1) : ∃ χ : ZMod p →*₀ ℂ, Cubic χ :=
  CubicQuadruplets.exists_cubic hp

/-- Both the ordinary count and the correction are independent of orientation. -/
theorem Results.orientation {χ : ZMod p →*₀ ℂ} (h : Cubic χ) (h' : Cubic ψ) :
    windows χ = windows ψ ∧ correction χ = correction ψ :=
  CubicQuadruplets.orientation h h'

/-- The elementary finite-field transport identity, for arbitrary test functions. -/
theorem Results.transport (h₂ : ringChar F ≠ 2) (h : Cubic χ) (f : F → ℂ) :
    ∑ u, f (P u) = (∑ t, f t) + ∑ x, χ x * f (q x) :=
  CubicQuadruplets.transport h₂ h f

/-- Corollary 2.1, with the point at infinity included and no isogeny premise. -/
theorem Results.four_position (h₂ : ringChar F ≠ 2) (h : Cubic χ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    1+four χ a b c d = -conj (χ (ratio a b c d)) * (t (param a b c d) : ℂ) :=
  CubicQuadruplets.four_position h₂ h hab hac had hbc hbd hcd

/-- Equality of the two opposite traces via the mixed sum. -/
theorem Results.opposite_trace (h₂ : ringChar F ≠ 2) (h : Cubic χ) {A : F}
    (hA : A ≠ 2) (hA' : A ≠ -2) : t A = t (-A) :=
  CubicQuadruplets.opposite_trace h₂ h hA hA'

/-- The two conjugate terms are real after the phase is combined. -/
theorem Results.four_pair (h₂ : ringChar F ≠ 2) (h : Cubic χ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    four χ a b c d + conj (four χ a b c d) =
      -2 - beta χ (ratio a b c d) * (t (param a b c d) : ℂ) :=
  CubicQuadruplets.four_pair h₂ h hab hac had hbc hbd hcd

/-- The projective triple sum, including its exact missing term. -/
theorem Results.chi_triple (h : Cubic χ) {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ z : F, χ (z+a)*χ (z+b)*χ (z+c)) =
      jacobi χ * conj (χ ((b-a)*(c-a)*(c-b))) - 1 :=
  CubicQuadruplets.chi_triple h hab hac hbc

/-- All three CM curves are specializations of this formula. -/
theorem Results.cm_trace (h₂ : ringChar F ≠ 2) (h : Cubic χ) {b : F} (hb : b ≠ 0) :
    (trace (0:F) (-27*b^2) : ℂ) =
    -(jacobi χ*conj (χ (2*b)) + conj (jacobi χ*conj (χ (2*b)))) :=
  CubicQuadruplets.cm_trace h₂ h hb

/-- The Jacobi form of Theorem 1.1. The factor 2 times the sum with its
conjugate is exactly four times the real part. -/
theorem Results.exact_jacobi (hp : 3 < p) (h : Cubic ψ) :
    let j := jacobi ψ * (conj (ψ 2) + conj (ψ 6))
    27*(windows ψ : ℂ) = (p:ℂ) - correction ψ + 2*(j+conj j)
      - 2*(trace (-99:ZMod p) 414 : ℂ) - 2*(trace (-21:ZMod p) 37 : ℂ)
      - beta ψ 3*(trace (-2835:ZMod p) 58158 : ℂ) :=
  CubicQuadruplets.exact_jacobi hp h

/-- Theorem 1.1. The left side counts precisely the ordinary integer starts.
The six traces use finite point counts on the displayed fixed models. -/
theorem Results.exact_formula (hp : 3 < p) (h : Cubic ψ) :
    27*(windows ψ : ℂ) = (p:ℂ) - correction ψ
      - 2*(trace (0:ZMod p) (-27) : ℂ) - 2*(trace (0:ZMod p) (-243) : ℂ)
      - 2*(trace (-99:ZMod p) 414 : ℂ) - 2*(trace (-21:ZMod p) 37 : ℂ)
      - beta ψ 3*(trace (-2835:ZMod p) 58158 : ℂ) :=
  CubicQuadruplets.exact_formula hp h

/-- The noncube CM traces satisfy one linear equation. In the cube case the
three values agree. -/
theorem Results.twists (h₂ : ringChar F ≠ 2) (h : Cubic χ) :
    let c₀ := trace (0:F) (-27)
    let c₁ := trace (0:F) (-243)
    let c₂ := trace (0:F) (-2187)
    (χ 3 = 1 → c₀=c₁ ∧ c₁=c₂) ∧ (χ 3 ≠ 1 → c₀+c₁+c₂=0) :=
  CubicQuadruplets.twists h₂ h

/-- The conditional decomposition of the corrected integer numerator. -/
theorem Results.conditional {χ : ZMod p →*₀ ℂ} (hp : 3 < p) (h : Cubic χ) :
    27*(windows χ : ℤ)-p+correction χ =
      if (∃ z : ZMod p, z^3=3) then
        -4*trace (0:ZMod p) (-27) - 2*trace (-99:ZMod p) 414 -
        2*trace (-21:ZMod p) 37 - 2*trace (-2835:ZMod p) 58158
      else
        2*trace (0:ZMod p) (-2187) - 2*trace (-99:ZMod p) 414 -
        2*trace (-21:ZMod p) 37 + trace (-2835:ZMod p) 58158 :=
  CubicQuadruplets.conditional hp h

/-- Normalized CM coordinates in terms of the Jacobi angle. -/
theorem Results.angles {χ : ZMod p →*₀ ℂ} (hp : 3 < p) (h : Cubic χ) :
    let g := angle χ
    let e := χ 3
    (trace (0:ZMod p) (-27) : ℂ) / root p = g+g⁻¹ ∧
    (trace (0:ZMod p) (-2187) : ℂ) / root p = g*e+(g*e)⁻¹ :=
  CubicQuadruplets.angles hp h

open scoped Classical in
/-- Count the windows in the first half twice, with exactly three central starts left over. -/
theorem Results.half_count {χ : ZMod p →*₀ ℂ} {m : ℕ} (h : Cubic χ) (hp : p=2*m+1) (hm : 3 ≤ m) :
    windows χ =
      2 * ((Ico 1 (m-2)).filter (fun i : ℕ => equalFour χ i)).card +
      ((Ico (m-2) (m+1)).filter (fun i : ℕ => equalFour χ i)).card :=
  CubicQuadruplets.half_count h hp hm

/-- A point of certified order determines the group cardinality within
an interval. For the Hasse interval take L=p+1−B and H=p+1+B. -/
theorem Results.order_certificate {G : Type} [AddGroup G] [Finite G] (P : G) {r N L H : ℕ}
    (ht : r • P = 0) (hq : ∀ q : ℕ, q.Prime → q ∣ r → (r/q) • P ≠ 0)
    (hN : r ∣ N) (hm : L ≤ N ∧ N ≤ H) (hc : L ≤ Nat.card G ∧ Nat.card G ≤ H)
    (hr : H < L+r) : addOrderOf P = r ∧ Nat.card G = N :=
  CubicQuadruplets.order_certificate P ht hq hN hm hc hr

/-- A family of cubic characters exists at every admissible prime. -/
theorem Results.family_exists : ∃ χ : Family, ∀ p : Admissible, Cubic (χ p) :=
  CubicQuadruplets.family_exists

/-- The unweighted step in Lemma 6.1 for any population in the dyadic range. -/
theorem Results.twisted_of_weighted {S : ℝ → Finset α} {N : α → ℝ} {g η x y z : α → ℂ}
    (hd : ∀ X, ∀ p ∈ S X, X ≤ N p ∧ N p ≤ 2*X)
    (ht : WeightedInput S N g η x y z) : Twisted S g η x y z :=
  CubicQuadruplets.twisted_of_weighted hd ht

/-- Sufficient weighted inputs for the paired observations at the admissible primes. -/
theorem Results.prime_twists_of_weighted {χ : Family}
    (ht : WeightedInput places (fun s => s.1.val) (gamma χ) (eta χ)
       (coord (-99) 414) (coord (-21) 37) (coord (-2835) 58158)) : PrimeTwists χ :=
  CubicQuadruplets.prime_twists_of_weighted ht

/-- Relative cardinalities of the two populations in Theorem 1.2. -/
theorem Results.density_rows {χ : Family} (h : ∀ p, Cubic (χ p)) (ht : PrimeTwists χ) (b : Bool) :
    Tendsto (fun X => ((primeClass b X).card:ℂ)/(primes X).card) atTop (𝓝 (mass b)) :=
  CubicQuadruplets.density_rows h ht b

/-- Theorem 1.2 with the analytic input isolated. Both conventions and every
moment from zero through four are covered with the actual prime counts. -/
theorem Results.prime_moments {χ : Family} (h : ∀ p, Cubic (χ p)) (ht : PrimeTwists χ)
    (correct : Bool) (r : ℕ) (hr : r ≤ 4) :
    HasMean primes (fun p => fluctuation χ correct p ^ r) (combined r) ∧
    ∀ b : Bool, HasMean (primeClass b) (fun p => fluctuation χ correct p ^ r) (row b r) :=
  CubicQuadruplets.prime_moments h ht correct r hr

end
end CubicQuadruplets
end
