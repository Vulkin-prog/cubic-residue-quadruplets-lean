module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Cubic-residue quadruplets and prime moment reductions

The independent statement file uses Mathlib only.
-/

open Finset Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace CubicQuadruplets
@[expose] public section
variable {F α : Type} [Field F] [Fintype F] [DecidableEq F] {χ : F →*₀ ℂ} {a b c d : F}
variable {p : ℕ} [Fact p.Prime] {ψ : ZMod p →*₀ ℂ}

/-- A nontrivial multiplicative character of exponent three. -/
def Cubic (χ : F →*₀ ℂ) :=
  (∀ x : F, x ≠ 0 → χ x ^ 3 = 1) ∧ ∃ x : F, x ≠ 0 ∧ χ x ≠ 1

/-- The order-two character regarded as a complex number. -/
def L (x : F) : ℂ := quadraticChar F x

/-- Count a Weierstrass curve by the fibres of its abscissa. -/
def points (a b : F) : ℕ :=
  1 + ∑ x : F, #{y : F | y^2 = x^3+a*x+b}

/-- The trace convention includes the point at infinity. -/
def trace (a b : F) : ℤ := (Fintype.card F : ℤ) + 1 - points a b

/-- The short model in the four-position identity. -/
def t (A : F) : ℤ := trace (-(6*A+15)) (A^2+14*A+22)

/-- The Jacobi sum in the orientation used for the triple sector. -/
def jacobi (χ : F →*₀ ℂ) : ℂ := ∑ x : F, χ x * χ (1-x)

/-- Ratio of the two differences. -/
def ratio (a b c d : F) := (c-d)/(a-b)

/-- Signed parameter of the elliptic quotient. -/
def param (a b c d : F) := (4*(a*b+c*d)-2*(a+b)*(c+d))/((a-b)*(c-d))

/-- The four-term sum with the numerator pair in positions a,b. -/
def four (χ : F →*₀ ℂ) (a b c d : F) :=
  ∑ z : F, χ ((z+a)*(z+b)*(z+c)^2*(z+d)^2)

/-- The real sum of the two conjugate character values. -/
def beta (χ : F →*₀ ℂ) (x : F) := χ x + conj (χ x)

/-- Nonzero cubic colours agree on the four consecutive entries. -/
def equalFour (χ : F →*₀ ℂ) (x : F) :=
  χ x = χ (x+1) ∧ χ x = χ (x+2) ∧ χ x = χ (x+3)

/-- Ordinary overlapping windows starting at integers 1 through p-4. -/
def windows {p : ℕ} [Fact p.Prime] (χ : ZMod p →*₀ ℂ) : ℕ := by
  classical
  exact ((Icc 1 (p-4)).filter (fun x : ℕ => equalFour χ x)).card

/-- Constant term and four exclusions. -/
def correction (χ : F →*₀ ℂ) : ℕ := by
  classical
  exact 26 + (if χ 2 = 1 then 18 else 0) +
    (if χ 2 = 1 ∧ χ 3 = 1 then 18 else 0)

/-- The monic third Chebyshev polynomial for the coordinate x+x⁻¹. -/
def P (u : F) := u^3-3*u

/-- Its split parameter, with the convention q(0)=0. -/
def q (x : F) := x+x⁻¹

/-- Mean over the indicated finite set, with the usual zero convention for
an empty set. All limits below have positive mass when divided. -/
def mean (S : ℝ → Finset α) (f : α → ℂ) (X : ℝ) :=
  (∑ p ∈ S X, f p) / ((S X).card : ℂ)

/-- A limit of dyadic means. -/
def HasMean (S : ℝ → Finset α) (f : α → ℂ) (v : ℂ) :=
  Tendsto (mean S f) atTop (𝓝 v)

/-- Symmetric-power traces in determinant-one normalization. -/
def symmTrace (x : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => x
  | n+2 => x*symmTrace x (n+1)-symmTrace x n

/-- A tensor with one angular coordinate and three symmetric powers. -/
def tensor (g x y z : α → ℂ) (h : ℤ) (i j k : ℕ) (p : α) :=
  g p ^ h * symmTrace (x p) i * symmTrace (y p) j * symmTrace (z p) k

/-- The input of Lemma 6.1 through degree four. -/
def Twisted (S : ℝ → Finset α) (g η x y z : α → ℂ) :=
  ∀ (h : ℤ) (u i j k : ℕ), u < 3 → h.natAbs+i+j+k ≤ 4 →
    HasMean S (fun p => η p ^ u * tensor g x y z h i j k p)
      (if h=0 ∧ u=0 ∧ i=0 ∧ j=0 ∧ k=0 then 1 else 0)

/-- Class-conditioned constants in degrees zero through four. -/
def row (b : Bool) (r : ℕ) : ℤ :=
  if r=0 then 1 else if r=2 then (if b then 44 else 17)
  else if r=4 then (if b then 4224 else 738) else 0

/-- All-prime constants in degrees zero through four. -/
def combined (r : ℕ) : ℤ :=
  if r=0 then 1 else if r=2 then 26 else if r=4 then 1900 else 0

/-- The expected relative mass of each class. -/
def mass (b : Bool) : ℂ := if b then 1/3 else 2/3

/-- The normalization used throughout the prime averages. -/
def root (p : ℕ) : ℂ := Real.sqrt p

/-- The angular parameter attached to the orientation of χ. -/
def angle (χ : ZMod p →*₀ ℂ) := -(jacobi χ*conj (χ 2)) / root p

/-- Prime indices, with the congruence stated as divisibility of p−1. -/
abbrev Admissible := {p : ℕ // p.Prime ∧ 3 < p ∧ 3 ∣ p-1}

/-- The field at each index is a prime field. -/
instance primeFact (p : Admissible) : Fact p.val.Prime := ⟨p.property.1⟩

/-- The actual prime set in the half-open real interval. -/
def primes (X : ℝ) : Finset Admissible := by
  classical
  exact ((range ⌈2*X⌉₊).subtype (fun p => p.Prime ∧ 3 < p ∧ 3 ∣ p-1)).filter
    (fun p => X ≤ (p.val:ℝ))

/-- The two conjugate degree-one observations over each split prime. -/
def places (X : ℝ) := primes X ×ˢ (univ : Finset Bool)

/-- One orientation at each admissible prime. -/
abbrev Family := ∀ p : Admissible, ZMod p.val →*₀ ℂ

/-- Both possible orientations are included in the mixed input. -/
def oriented (χ : Family) (s : Admissible × Bool) : ZMod s.1.val →*₀ ℂ :=
  if s.2 then χ s.1 else (starRingEnd ℂ).toMonoidWithZeroHom.comp (χ s.1)

/-- The normalized Jacobi parameter, including its conjugate over the second place. -/
def gamma (χ : Family) (s : Admissible × Bool) := angle (oriented χ s)

/-- Cubic class of three at a marked place. -/
def eta (χ : Family) (s : Admissible × Bool) := oriented χ s 3

/-- A fixed rational Weierstrass trace divided by the square root of the prime. -/
def coord (a b : ℤ) (s : Admissible × Bool) : ℂ :=
  (trace (a:ZMod s.1.val) (b:ZMod s.1.val) : ℂ) / root s.1.val

/-- The precise twisted-average input in the degree-one population. -/
def PrimeTwists (χ : Family) :=
  Twisted places (gamma χ) (eta χ) (coord (-99) 414) (coord (-21) 37) (coord (-2835) 58158)

/-- Finite counts with or without the boundary correction. -/
def fluctuation (χ : Family) (correct : Bool) (p : Admissible) : ℂ :=
  (27*windows (χ p) - (p.val:ℂ) + if correct then (correction (χ p):ℂ) else 0) / root p.val

/-- A cubic congruence on the prime field selects the stratum. -/
def primeClass (b : Bool) (X : ℝ) :=
  (primes X).filter (fun p => decide (∃ z : ZMod p.val, z^3=3) = b)

/-- Log-weighted sum divided by X in the dyadic interval. -/
def logSum (S : ℝ → Finset α) (N : α → ℝ) (f : α → ℂ) (X : ℝ) :=
  (∑ p ∈ S X, (Real.log (N p) : ℂ)*f p) / (X:ℂ)

/-- The weighted analytic claims after higher powers and bad places
are removed. Each fixed tuple may have its own uniform bound. -/
def WeightedInput (S : ℝ → Finset α) (N : α → ℝ) (g η x y z : α → ℂ) :=
  ∀ (h : ℤ) (u i j k : ℕ), u < 3 → h.natAbs+i+j+k ≤ 4 →
    let f := fun p => η p ^ u * tensor g x y z h i j k p
    (∃ B : ℝ, 0 ≤ B ∧ ∀ X, ∀ p ∈ S X, ‖f p‖ ≤ B) ∧
    Tendsto (logSum S N f) atTop
      (𝓝 (if h=0 ∧ u=0 ∧ i=0 ∧ j=0 ∧ k=0 then (1:ℂ) else 0))

/-- Every admissible prime supports a genuine cubic character. -/
theorem Results.exists_cubic (hp : 3 ∣ p-1) : ∃ χ : ZMod p →*₀ ℂ, Cubic χ := by sorry

/-- Both the ordinary count and the correction are independent of orientation. -/
theorem Results.orientation {χ : ZMod p →*₀ ℂ} (h : Cubic χ) (h' : Cubic ψ) :
    windows χ = windows ψ ∧ correction χ = correction ψ := by sorry

/-- The elementary finite-field transport identity, for arbitrary test functions. -/
theorem Results.transport (h₂ : ringChar F ≠ 2) (h : Cubic χ) (f : F → ℂ) :
    ∑ u, f (P u) = (∑ t, f t) + ∑ x, χ x * f (q x) := by sorry

/-- Corollary 2.1, with the point at infinity included and no isogeny premise. -/
theorem Results.four_position (h₂ : ringChar F ≠ 2) (h : Cubic χ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    1+four χ a b c d = -conj (χ (ratio a b c d)) * (t (param a b c d) : ℂ) := by sorry

/-- Equality of the two opposite traces via the mixed sum. -/
theorem Results.opposite_trace (h₂ : ringChar F ≠ 2) (h : Cubic χ) {A : F}
    (hA : A ≠ 2) (hA' : A ≠ -2) : t A = t (-A) := by sorry

/-- The two conjugate terms are real after the phase is combined. -/
theorem Results.four_pair (h₂ : ringChar F ≠ 2) (h : Cubic χ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    four χ a b c d + conj (four χ a b c d) =
      -2 - beta χ (ratio a b c d) * (t (param a b c d) : ℂ) := by sorry

/-- The projective triple sum, including its exact missing term. -/
theorem Results.chi_triple (h : Cubic χ) {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ z : F, χ (z+a)*χ (z+b)*χ (z+c)) =
      jacobi χ * conj (χ ((b-a)*(c-a)*(c-b))) - 1 := by sorry

/-- All three CM curves are specializations of this formula. -/
theorem Results.cm_trace (h₂ : ringChar F ≠ 2) (h : Cubic χ) {b : F} (hb : b ≠ 0) :
    (trace (0:F) (-27*b^2) : ℂ) =
    -(jacobi χ*conj (χ (2*b)) + conj (jacobi χ*conj (χ (2*b)))) := by sorry

/-- The Jacobi form of Theorem 1.1. The factor 2 times the sum with its
conjugate is exactly four times the real part. -/
theorem Results.exact_jacobi (hp : 3 < p) (h : Cubic ψ) :
    let j := jacobi ψ * (conj (ψ 2) + conj (ψ 6))
    27*(windows ψ : ℂ) = (p:ℂ) - correction ψ + 2*(j+conj j)
      - 2*(trace (-99:ZMod p) 414 : ℂ) - 2*(trace (-21:ZMod p) 37 : ℂ)
      - beta ψ 3*(trace (-2835:ZMod p) 58158 : ℂ) := by sorry

/-- Theorem 1.1. The left side counts precisely the ordinary integer starts.
The six traces use finite point counts on the displayed fixed models. -/
theorem Results.exact_formula (hp : 3 < p) (h : Cubic ψ) :
    27*(windows ψ : ℂ) = (p:ℂ) - correction ψ
      - 2*(trace (0:ZMod p) (-27) : ℂ) - 2*(trace (0:ZMod p) (-243) : ℂ)
      - 2*(trace (-99:ZMod p) 414 : ℂ) - 2*(trace (-21:ZMod p) 37 : ℂ)
      - beta ψ 3*(trace (-2835:ZMod p) 58158 : ℂ) := by sorry

/-- The noncube CM traces satisfy one linear equation. In the cube case the
three values agree. -/
theorem Results.twists (h₂ : ringChar F ≠ 2) (h : Cubic χ) :
    let c₀ := trace (0:F) (-27)
    let c₁ := trace (0:F) (-243)
    let c₂ := trace (0:F) (-2187)
    (χ 3 = 1 → c₀=c₁ ∧ c₁=c₂) ∧ (χ 3 ≠ 1 → c₀+c₁+c₂=0) := by sorry

/-- The conditional decomposition of the corrected integer numerator. -/
theorem Results.conditional {χ : ZMod p →*₀ ℂ} (hp : 3 < p) (h : Cubic χ) :
    27*(windows χ : ℤ)-p+correction χ =
      if (∃ z : ZMod p, z^3=3) then
        -4*trace (0:ZMod p) (-27) - 2*trace (-99:ZMod p) 414 -
        2*trace (-21:ZMod p) 37 - 2*trace (-2835:ZMod p) 58158
      else
        2*trace (0:ZMod p) (-2187) - 2*trace (-99:ZMod p) 414 -
        2*trace (-21:ZMod p) 37 + trace (-2835:ZMod p) 58158 := by sorry

/-- Normalized CM coordinates in terms of the Jacobi angle. -/
theorem Results.angles {χ : ZMod p →*₀ ℂ} (hp : 3 < p) (h : Cubic χ) :
    let g := angle χ
    let e := χ 3
    (trace (0:ZMod p) (-27) : ℂ) / root p = g+g⁻¹ ∧
    (trace (0:ZMod p) (-2187) : ℂ) / root p = g*e+(g*e)⁻¹ := by sorry

open scoped Classical in
/-- Count the windows in the first half twice, with exactly three central starts left over. -/
theorem Results.half_count {χ : ZMod p →*₀ ℂ} {m : ℕ} (h : Cubic χ) (hp : p=2*m+1) (hm : 3 ≤ m) :
    windows χ =
      2 * ((Ico 1 (m-2)).filter (fun i : ℕ => equalFour χ i)).card +
      ((Ico (m-2) (m+1)).filter (fun i : ℕ => equalFour χ i)).card := by sorry

/-- A point of certified order determines the group cardinality within
an interval. For the Hasse interval take L=p+1−B and H=p+1+B. -/
theorem Results.order_certificate {G : Type} [AddGroup G] [Finite G] (P : G) {r N L H : ℕ}
    (ht : r • P = 0) (hq : ∀ q : ℕ, q.Prime → q ∣ r → (r/q) • P ≠ 0)
    (hN : r ∣ N) (hm : L ≤ N ∧ N ≤ H) (hc : L ≤ Nat.card G ∧ Nat.card G ≤ H)
    (hr : H < L+r) : addOrderOf P = r ∧ Nat.card G = N := by sorry

/-- A family of cubic characters exists at every admissible prime. -/
theorem Results.family_exists : ∃ χ : Family, ∀ p : Admissible, Cubic (χ p) := by sorry

/-- The unweighted step in Lemma 6.1 for any population in the dyadic range. -/
theorem Results.twisted_of_weighted {S : ℝ → Finset α} {N : α → ℝ} {g η x y z : α → ℂ}
    (hd : ∀ X, ∀ p ∈ S X, X ≤ N p ∧ N p ≤ 2*X)
    (ht : WeightedInput S N g η x y z) : Twisted S g η x y z := by sorry

/-- Sufficient weighted inputs for the paired observations at the admissible primes. -/
theorem Results.prime_twists_of_weighted {χ : Family}
    (ht : WeightedInput places (fun s => s.1.val) (gamma χ) (eta χ)
       (coord (-99) 414) (coord (-21) 37) (coord (-2835) 58158)) : PrimeTwists χ := by sorry

/-- Relative cardinalities of the two populations in Theorem 1.2. -/
theorem Results.density_rows {χ : Family} (h : ∀ p, Cubic (χ p)) (ht : PrimeTwists χ) (b : Bool) :
    Tendsto (fun X => ((primeClass b X).card:ℂ)/(primes X).card) atTop (𝓝 (mass b)) := by sorry

/-- Theorem 1.2 with the analytic input isolated. Both conventions and every
moment from zero through four are covered with the actual prime counts. -/
theorem Results.prime_moments {χ : Family} (h : ∀ p, Cubic (χ p)) (ht : PrimeTwists χ)
    (correct : Bool) (r : ℕ) (hr : r ≤ 4) :
    HasMean primes (fun p => fluctuation χ correct p ^ r) (combined r) ∧
    ∀ b : Bool, HasMean (primeClass b) (fun p => fluctuation χ correct p ^ r) (row b r) := by sorry

end
end CubicQuadruplets
end
