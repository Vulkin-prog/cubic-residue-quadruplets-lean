module

public import CubicQuadruplets.Partitions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The exact consecutive-window formula -/
namespace CubicQuadruplets
open Finset
open scoped ComplexConjugate
public section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {χ : F →*₀ ℂ}

theorem sector_sum (h₂ : ringChar F ≠ 2) (h : Cubic χ) :
    (∑ z, sectors (χ z) (χ (z+1)) (χ (z+2)) (χ (z+3))) =
    -10 + 2 * jacobi χ * (conj (χ 2) + conj (χ 6)) +
      (four χ 0 1 2 3 + four χ 0 2 1 3 + four χ 0 3 1 2) := by
  have h2 := Ring.two_ne_zero h₂
  have h3 : (3:F) ≠ 0 := neg_ne_zero.mp (minus_three h).1
  have h1 := (one_ne_zero : (1:F) ≠ 0)
  obtain ⟨h12,h13,h23⟩ := distinct_sites h2
  have e01 := chi_pair h h1.symm
  have e02 := chi_pair h h2.symm
  have e03 := chi_pair h h3.symm
  have e012 := chi_triple h h1.symm h2.symm h12
  have e013 := chi_triple h h1.symm h3.symm h13
  have e023 := chi_triple h h2.symm h3.symm h23
  have e123 := chi_triple h h12 h13 h23
  simp only [add_zero] at e01 e02 e03 e012 e013 e023
  rw [show (1-0:F)*(2-0)*(2-1)=2 by ring] at e012
  rw [show (1-0:F)*(3-0)*(3-1)=6 by ring] at e013
  rw [show (2-0:F)*(3-0)*(3-2)=6 by ring] at e023
  rw [show (2-1:F)*(3-1)*(3-2)=2 by ring] at e123
  simp only [sectors,sum_add_distrib,e01,e02,e03,chi_pair h h12,chi_pair h h13,
    chi_pair h h23,e012,e013,e023,e123,four,map_mul,map_pow,add_zero]
  ring

theorem cm_pair (h₂ : ringChar F ≠ 2) (h : Cubic χ) :
    let j := jacobi χ * (conj (χ 2) + conj (χ 6))
    j + conj j = -(trace (0:F) (-27) : ℂ) - (trace (0:F) (-243) : ℂ) := by
  have h₃ : (3:F) ≠ 0 := neg_ne_zero.mp (minus_three h).1
  have he := cm_trace h₂ h (one_ne_zero : (1:F) ≠ 0)
  have hf := cm_trace h₂ h h₃
  rw [one_pow,mul_one,mul_one] at he
  rw [show (-27:F)*3^2 = -243 by ring,show (2:F)*3=6 by ring] at hf
  dsimp only
  rw [mul_add,map_add]
  linear_combination he+hf

variable {p : ℕ} [Fact p.Prime] {ψ : ZMod p →*₀ ℂ}

/-- The Jacobi form of Theorem 1.1. The factor 2 times the sum with its
conjugate is exactly four times the real part. -/
theorem exact_jacobi (hp : 3 < p) (h : Cubic ψ) :
    let j := jacobi ψ * (conj (ψ 2) + conj (ψ 6))
    27*(windows ψ : ℂ) = (p:ℂ) - correction ψ + 2*(j+conj j)
      - 2*(trace (-99:ZMod p) 414 : ℂ) - 2*(trace (-21:ZMod p) 37 : ℂ)
      - beta ψ 3*(trace (-2835:ZMod p) 58158 : ℂ) := by
  have h₂ : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  have he := full_expansion hp h
  simp only [start,total,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    ← map_sum,sector_sum h₂ h] at he
  have hf := partitions h₂ h
  dsimp only at hf ⊢
  simp only [map_add,map_mul,map_neg,map_ofNat] at he hf ⊢
  linear_combination -he+hf

/-- Theorem 1.1. The left side counts precisely the ordinary integer starts.
The six traces use finite point counts on the displayed fixed models. -/
theorem exact_formula (hp : 3 < p) (h : Cubic ψ) :
    27*(windows ψ : ℂ) = (p:ℂ) - correction ψ
      - 2*(trace (0:ZMod p) (-27) : ℂ) - 2*(trace (0:ZMod p) (-243) : ℂ)
      - 2*(trace (-99:ZMod p) 414 : ℂ) - 2*(trace (-21:ZMod p) 37 : ℂ)
      - beta ψ 3*(trace (-2835:ZMod p) 58158 : ℂ) := by
  have h₂ : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  have he := exact_jacobi hp h
  have hf := cm_pair h₂ h
  dsimp only at he hf
  rw [hf] at he
  linear_combination he

end
end CubicQuadruplets
