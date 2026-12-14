module

public import CubicQuadruplets.Model
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cubic orthogonality with zero values included -/

namespace CubicQuadruplets
open Finset
open scoped ComplexConjugate
public section

variable {F : Type} [Field F] {χ : F →*₀ ℂ}

theorem even_chi (h : Cubic χ) (x : F) : χ (-x) = χ x := by
  have ha := h.1 (-1) (by simp)
  have he : χ (-1) = 1 := by
    rwa [pow_succ,← map_pow,neg_one_sq,map_one,one_mul] at ha
  rw [← neg_one_mul,map_mul,he,one_mul]

theorem conj_chi (h : Cubic χ) (x : F) : conj (χ x) = χ x ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hu : ‖χ x‖ = 1 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    change ‖χ x‖^3 = (1:ℝ)^3
    rw [← norm_pow,h.1 _ hx,norm_one,one_pow]
  rw [← Complex.inv_eq_conj hu]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact h.1 _ hx)

theorem inv_chi (h : Cubic χ) (x : F) : χ x⁻¹ = χ x ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [map_inv₀]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact h.1 _ hx)

theorem chi_trichotomy (h : Cubic χ) (x : F) (hx : x ≠ 0) :
    χ x = 1 ∨ 1 + χ x + χ x^2 = 0 := by
  apply or_iff_not_imp_left.mpr
  intro hn
  apply (mul_left_cancel₀ (sub_ne_zero.mpr hn))
  rw [mul_zero]
  linear_combination h.1 _ hx

variable [Fintype F]

theorem chi_sum (h : Cubic χ) : ∑ x, χ x = 0 := by
  obtain ⟨a,ha,ha'⟩ := h.2
  have hs : χ a * (∑ x, χ x) = ∑ x, χ x := by
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun x => (map_mul χ a x).symm
  exact (mul_eq_zero.mp (show (χ a - 1) * (∑ x, χ x) = 0 by rw [sub_mul,one_mul,hs,sub_self])).resolve_left
    (sub_ne_zero.mpr ha')

theorem chi_square_sum (h : Cubic χ) : ∑ x, χ x ^ 2 = 0 := by
  have hs := congrArg (conj : ℂ → ℂ) (chi_sum h)
  simpa only [map_sum,map_zero,conj_chi h] using hs

/-- Count a map's full fibres with an arbitrary weight on its target. -/
theorem fibre_sum {U V : Type} [Fintype U] [Fintype V] [DecidableEq V]
    (g : U → V) (w : V → ℂ) :
    ∑ x, w (g x) = ∑ y, (#{x | g x = y} : ℂ) * w y := by
  rw [← sum_fiberwise univ g (fun x => w (g x))]
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ _x ∈ univ.filter (fun x => g x = y), w y :=
      sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2
    _ = _ := by rw [sum_const,nsmul_eq_mul]

variable [DecidableEq F]

/-- Every cubic fibre has size 1 + χ + χ², including the fibre at zero. -/
theorem cube_count (h : Cubic χ) (a : F) :
    (#{x : F | x^3 = a} : ℂ) = 1 + χ a + χ a^2 := by
  classical
  let c (y : F) := #{x : F | x^3 = y}
  let d (y : F) := if y = 0 then 1 else if χ y = 1 then 3 else (0 : ℕ)
  have hu (y : F) : (d y : ℂ) = 1 + χ y + χ y^2 := by
    by_cases hy : y = 0
    · simp [hy,d]
    rcases chi_trichotomy h y hy with h₁ | h₂
    · norm_num [d,hy,h₁]
    have hn : χ y ≠ 1 := by intro he; norm_num [he] at h₂
    simp [d,hy,hn,h₂]
  have hb (y : F) (_ : y ∈ univ) : c y ≤ d y := by
    by_cases hy : y = 0
    · simp [c,d,hy,Finset.card_le_one]
    by_cases he : χ y = 1
    · simp only [d, ite_eq_right hy,ite_eq_left he]
      have hs : (univ.filter (fun x : F => x^3=y)) = (Polynomial.nthRoots 3 y).toFinset := by
        ext x
        simp [Polynomial.mem_nthRoots (by decide : (0:ℕ)<3)]
      exact (by unfold c; rw [hs]; exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))
    have hz : (univ.filter (fun x : F => x^3 = y)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain rfl := (mem_filter.mp hx).2
      exact he ((map_pow χ x 3).trans (h.1 x (by intro h'; simp [h'] at hy)))
    simp [c,hz]
  have heq : ∑ y, c y = ∑ y, d y := by
    have hc := sum_card_fiberwise_eq_card_filter (univ : Finset F) univ (fun x => x^3)
    have hd : (↑(∑ y, d y) : ℂ) = (Fintype.card F : ℂ) := by
      push_cast
      simp only [hu,sum_add_distrib,chi_sum h,chi_square_sum h]
      simp
    have hd' : ∑ y, d y = Fintype.card F := by exact_mod_cast hd
    simpa [c,hd'] using hc
  change (c a : ℂ) = _
  rw [(sum_eq_sum_iff_of_le hb).mp heq _ (mem_univ a),hu]

theorem cube_sum (h : Cubic χ) (w : F → ℂ) :
    ∑ x, w (x^3) = ∑ x, (1+χ x+χ x^2) * w x := by
  rw [fibre_sum (fun x : F => x^3)]
  simp only [cube_count h]

/-- The nontrivial cubic character supplies the square root of -3
needed for the exceptional fibres, with no choice of orientation. -/
theorem minus_three (h : Cubic χ) : (-3:F) ≠ 0 ∧ IsSquare (-3:F) := by
  have he := cube_count h 1
  norm_num at he
  have hc : 1 < #{x : F | x^3 = 1} := by
    have hh : #{x : F | x^3 = 1} = 3 := by exact_mod_cast he
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hc
  obtain ⟨z,hz,hn⟩ : ∃ z : F, z^3=1 ∧ z ≠ 1 := by
    by_cases h₁ : x=1
    · exact ⟨y,(mem_filter.mp hy).2,fun e => hxy (h₁.trans e.symm)⟩
    exact ⟨x,(mem_filter.mp hx).2,h₁⟩
  have hq : z^2+z+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [mul_zero]
    linear_combination hz
  constructor
  · intro he'
    apply hn
    apply sub_eq_zero.mp
    apply (sq_eq_zero_iff).mp
    linear_combination hq + z*he'
  · exact ⟨2*z+1,by linear_combination -4*hq⟩

end
end CubicQuadruplets
