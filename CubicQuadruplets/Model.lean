module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Cubic-residue quadruplets and prime moment reductions

The definitions are repeated verbatim in Challenge.lean. A single module
also keeps the generated proofs for numerals aligned in the two builds.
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

end
end CubicQuadruplets
end
