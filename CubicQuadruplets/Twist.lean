module

public import CubicQuadruplets.Walk
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Cubic torsion costs no angular degree -/
namespace CubicQuadruplets
open Finset
noncomputable section
@[expose] public section

variable {α : Type} {S : ℝ → Finset α} {g x y z η : α → ℂ}

/-- The two classes of the cubic prescription. True selects the identity class. -/
def stratum (η : α → ℂ) (b : Bool) (p : α) : ℂ :=
  if decide (η p=1)=b then 1 else 0

theorem cube_nonzero {a : ℂ} (ha : a^3=1) : a ≠ 0 := by
  intro e
  simp [e] at ha

theorem cube_reduce {a : ℂ} (ha : a^3=1) (v : ℤ) :
    a ^ (v%3).toNat = a ^ v := by
  have he : a^(3:ℤ)=1 := by exact_mod_cast ha
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega)]
  calc
    _ = a^(v%3) * (a^(3:ℤ))^(v/3) := by rw [he,one_zpow,mul_one]
    _ = _ := by rw [← zpow_mul,← zpow_add₀ (cube_nonzero ha),Int.emod_add_mul_ediv]

theorem twist_shift (ht : Twisted S g η x y z) (hη : ∀ X, ∀ p ∈ S X, η p^3=1) :
    Twisted S (fun p => g p * η p) η x y z := by
  intro h u i j k hu hd
  let v := (h+u)%3
  apply (ht h v.toNat i j k (by unfold v;omega) hd).change
  · intro X p hp
    unfold tensor v
    rw [cube_reduce (hη X p hp),zpow_add₀ (cube_nonzero (hη X p hp)),zpow_natCast,mul_zpow]
    ring
  · by_cases hh : h=0
    · have he : v.toNat = u := by unfold v;omega
      rw [he]
    simp [hh]

theorem projector {a : ℂ} (ha : a^3=1) :
    (if a=1 then (1:ℂ) else 0) = (1/3)*(1+a+a^2) := by
  split
  · rename_i h
    rw [h]
    norm_num
  · rename_i h
    have hu : 1+a+a^2 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      rw [mul_zero]
      linear_combination ha
    rw [hu,mul_zero]

theorem twist_select (ht : Twisted S g η x y z) (hη : ∀ X, ∀ p ∈ S X, η p^3=1)
    (b : Bool) : Functional S g x y z (stratum η b) (mass b) := by
  intro h i j k hd
  have h₀ := ht h 0 i j k (by decide) hd
  have h₁ := ht h 1 i j k (by decide) hd
  have h₂ := ht h 2 i j k (by decide) hd
  have hc := (((h₀.add h₁).add h₂).scale (1/3))
  cases b
  · apply (h₀.sub hc).change
    · intro X p hp
      have hh := projector (hη X p hp)
      simp only [pow_zero,pow_one,one_mul,stratum]
      by_cases he : η p=1
      · simp [he]
        ring
      · simp only [he,decide_false,ite_true]
        rw [ite_eq_right he] at hh
        linear_combination tensor g x y z h i j k p*hh
    · simp [mass]
      split <;> norm_num
  · apply hc.change
    · intro X p hp
      simp only [pow_zero,pow_one,one_mul,stratum,decide_eq_true_eq]
      rw [projector (hη X p hp)]
      ring
    · simp [mass]

end
end
end CubicQuadruplets
