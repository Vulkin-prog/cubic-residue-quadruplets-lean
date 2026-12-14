module

public import CubicQuadruplets.Conditional
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Twisted averages and a degree-limited moment calculus

S may be a family of finite sets of places. A cubic twist is indexed
by one of the three integer representatives 0,1,2. A gamma exponent
may have either sign.
-/
namespace CubicQuadruplets
open Filter Finset
open scoped Topology
noncomputable section
@[expose] public section

variable {α : Type}

/-- The weighted constant coefficient functional restricted to total degree four. -/
def Functional (S : ℝ → Finset α) (g x y z w : α → ℂ) (c : ℂ) :=
  ∀ (h : ℤ) (i j k : ℕ), h.natAbs+i+j+k ≤ 4 →
    HasMean S (fun p => w p * tensor g x y z h i j k p)
      (if h=0 ∧ i=0 ∧ j=0 ∧ k=0 then c else 0)

/-- Linear form for each of the two conditioning regimes. -/
def form (a b : ℤ) (g x y z : α → ℂ) (p : α) :=
  (a:ℂ)*(g p+(g p)⁻¹)-2*x p-2*y p+(b:ℂ)*z p

variable {S : ℝ → Finset α} {f g x y z w η : α → ℂ} {c d : ℂ}

theorem mean_add (S : ℝ → Finset α) (f g : α → ℂ) (X : ℝ) :
    mean S (fun p => f p + g p) X = mean S f X + mean S g X := by
  simp only [mean,sum_add_distrib,add_div]

theorem mean_sub (S : ℝ → Finset α) (f g : α → ℂ) (X : ℝ) :
    mean S (fun p => f p - g p) X = mean S f X - mean S g X := by
  simp only [mean,sum_sub_distrib,sub_div]

theorem mean_scale (S : ℝ → Finset α) (r : ℂ) (f : α → ℂ) (X : ℝ) :
    mean S (fun p => r * f p) X = r * mean S f X := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

theorem HasMean.add (hf : HasMean S f c) (hg : HasMean S g d) :
    HasMean S (fun p => f p + g p) (c+d) := by
  unfold HasMean
  simp_rw [show mean S (fun p => f p + g p) = (fun X => mean S f X + mean S g X) by ext;rw [mean_add]]
  exact Tendsto.add hf hg

theorem HasMean.sub (hf : HasMean S f c) (hg : HasMean S g d) :
    HasMean S (fun p => f p - g p) (c-d) := by
  unfold HasMean
  rw [show mean S (fun p => f p - g p) = (fun X => mean S f X - mean S g X) by funext X;rw [mean_sub]]
  exact Tendsto.sub hf hg

theorem HasMean.scale (hf : HasMean S f c) (a : ℂ) :
    HasMean S (fun p => a * f p) (a*c) := by
  unfold HasMean
  rw [show mean S (fun p => a*f p) = (fun X => a*mean S f X) by funext X;rw [mean_scale]]
  exact Tendsto.const_mul _ hf

theorem HasMean.change (hf : HasMean S f c) (he : ∀ X, ∀ p ∈ S X, f p = g p)
    (hc : c = d) : HasMean S g d := by
  have heq : mean S f = mean S g := by
    funext X
    unfold mean
    rw [sum_congr rfl (he X)]
  unfold HasMean
  rw [← heq,← hc]
  exact hf

end
end
end CubicQuadruplets
