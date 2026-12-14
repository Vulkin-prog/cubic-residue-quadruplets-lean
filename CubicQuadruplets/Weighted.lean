module

public import CubicQuadruplets.Unweight
import Mathlib.Tactic.IntervalCases

/-! # The finite routing of the twisted prime number theorems -/
namespace CubicQuadruplets
open Filter Finset
open scoped Topology
noncomputable section
@[expose] public section

variable {α : Type}

/-- The unweighted step in Lemma 6.1 for any population in the dyadic range. -/
theorem twisted_of_weighted {S : ℝ → Finset α} {N : α → ℝ} {g η x y z : α → ℂ}
    (hd : ∀ X, ∀ p ∈ S X, X ≤ N p ∧ N p ≤ 2*X)
    (ht : WeightedInput S N g η x y z) : Twisted S g η x y z := by
  intro h u i j k hu hk
  obtain ⟨⟨B,hb,hf⟩,hp⟩ := ht h u i j k hu hk
  apply remove_log hd hb hf hp
  simpa [tensor,symmTrace] using (ht 0 0 0 0 0 (by decide) (by decide)).2

/-- Sufficient weighted inputs for the paired observations at the admissible primes. -/
theorem prime_twists_of_weighted {χ : Family}
    (ht : WeightedInput places (fun s => s.1.val) (gamma χ) (eta χ)
       (coord (-99) 414) (coord (-21) 37) (coord (-2835) 58158)) : PrimeTwists χ := by
  apply twisted_of_weighted _ ht
  intro X s hs
  obtain ⟨hl,hu⟩ := (mem_primes s.1 X).mp (mem_product.mp hs).1
  exact ⟨hl,hu.le⟩

/-- All indices in the literal finite prescription. -/
def routes : Finset (ℤ × ℕ × ℕ × ℕ × ℕ) :=
  ((Icc (-4:ℤ) 4) ×ˢ range 3 ×ˢ range 5 ×ˢ range 5 ×ˢ range 5).filter
    (fun p => p.1.natAbs+p.2.2.1+p.2.2.2.1+p.2.2.2.2 ≤ 4)

theorem mem_routes (h : ℤ) (u i j k : ℕ) :
    (h,u,i,j,k) ∈ routes ↔ u<3 ∧ h.natAbs+i+j+k ≤ 4 := by
  simp only [routes,mem_filter,mem_product,mem_Icc,mem_range]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem num_routes : routes.card = 315 := by decide +kernel

/-- In a two-index term the only equal ranks are two or three.
In a three-index term the degree-four index is a permutation of 2,1,1. -/
theorem rank_cases (h : ℤ) (i j k : ℕ) (hd : h.natAbs+i+j+k ≤ 4)
    (hi : 0 < i) (hj : 0 < j) :
    (k=0 → i+1=j+1 → (i=1 ∧ j=1) ∨ (i=2 ∧ j=2)) ∧
    (0 < k → (i=1 ∧ j=1 ∧ k=1 ∧ h.natAbs ≤ 1) ∨
      (h=0 ∧ ((i=2 ∧ j=1 ∧ k=1) ∨ (i=1 ∧ j=2 ∧ k=1) ∨ (i=1 ∧ j=1 ∧ k=2)))) := by
  omega

end
end
end CubicQuadruplets
