module

public import CubicQuadruplets.Exact
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Character existence, orientation and conditional integer formulas -/
namespace CubicQuadruplets
open Finset
open scoped ComplexConjugate
public section

variable {p : ℕ} [Fact p.Prime] {χ ψ : ZMod p →*₀ ℂ}

/-- Every admissible prime supports a genuine cubic character. -/
theorem exists_cubic (hp : 3 ∣ p-1) : ∃ χ : ZMod p →*₀ ℂ, Cubic χ := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod p)ˣ) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  have hd : 3 ∣ Nat.card (MulChar (ZMod p) ℂ) := by
    rwa [MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,Nat.card_eq_fintype_card,ZMod.card_units]
  obtain ⟨μ,hμ⟩ := exists_prime_orderOf_dvd_card' 3 hd
  let f : ZMod p →*₀ ℂ := { μ.toMonoidHom with map_zero' := μ.map_zero }
  refine ⟨f,?_,?_⟩
  · intro x hx
    let a := Units.mk0 x hx
    change (μ a.val)^3=1
    rw [← MulChar.pow_apply_coe,← hμ,pow_orderOf_eq_one,MulChar.one_apply_coe]
  · by_contra! h
    have hu : μ=1 := MulChar.ext fun a => (h _ a.ne_zero).trans (MulChar.one_apply_coe a).symm
    rw [hu,orderOf_one] at hμ
    contradiction

theorem cube_iff (h : Cubic χ) (x : ZMod p) (hx : x ≠ 0) :
    χ x=1 ↔ ∃ z, z^3=x := by
  constructor
  · intro he
    have hc := cube_count h x
    rw [he,one_pow] at hc
    have hc' : #{z : ZMod p | z^3=x} = 3 := by exact_mod_cast (show
        (#{z : ZMod p | z^3=x}:ℂ)=3 by rw [hc];norm_num)
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < #{z : ZMod p | z^3=x})
    exact ⟨z,(mem_filter.mp hz).2⟩
  · rintro ⟨z,rfl⟩
    rw [map_pow,h.1 _ (by intro hz;simp [hz] at hx)]

theorem colour_iff (h : Cubic χ) (h' : Cubic ψ) (x y : ZMod p) : χ x=χ y ↔ ψ x=ψ y := by
  by_cases hx : x=0
  · rw [hx,map_zero,map_zero,eq_comm (a:=(0:ℂ)) (b:=χ y),eq_comm (a:=(0:ℂ)) (b:=ψ y)]
    simp
  by_cases hy : y=0
  · simp [hy]
  have hc := (cube_iff h _ (div_ne_zero hx hy)).trans (cube_iff h' _ (div_ne_zero hx hy)).symm
  rwa [map_div₀,map_div₀,div_eq_one_iff_eq ((map_ne_zero χ).mpr hy),
    div_eq_one_iff_eq ((map_ne_zero ψ).mpr hy)] at hc

/-- Both the ordinary count and the correction are independent of orientation. -/
theorem orientation (h : Cubic χ) (h' : Cubic ψ) :
    windows χ = windows ψ ∧ correction χ = correction ψ := by
  have he (x : ZMod p) : χ x = 1 ↔ ψ x = 1 := by simpa using colour_iff h h' x 1
  constructor
  · unfold windows
    congr 1
    ext x
    simp only [mem_filter]
    simp only [equalFour,colour_iff h h']
  · simp only [correction,he]

/-- The conditional decomposition of the corrected integer numerator. -/
theorem conditional (hp : 3 < p) (h : Cubic χ) :
    27*(windows χ : ℤ)-p+correction χ =
      if (∃ z : ZMod p, z^3=3) then
        -4*trace (0:ZMod p) (-27) - 2*trace (-99:ZMod p) 414 -
        2*trace (-21:ZMod p) 37 - 2*trace (-2835:ZMod p) 58158
      else
        2*trace (0:ZMod p) (-2187) - 2*trace (-99:ZMod p) 414 -
        2*trace (-21:ZMod p) 37 + trace (-2835:ZMod p) 58158 := by
  have h₂ : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n];omega
  have h₃ : (3:ZMod p) ≠ 0 := neg_ne_zero.mp (minus_three h).1
  have he := exact_formula hp h
  have ht := twists h₂ h
  dsimp only at ht
  by_cases h3 : χ 3=1
  · obtain ⟨ea,_⟩ := ht.1 h3
    rw [ite_eq_left ((cube_iff h _ h₃).mp h3),ea]
    rw [beta,h3,map_one,ea] at he
    apply Int.cast_injective (α:=ℂ)
    push_cast
    linear_combination he
  · have hb : beta χ 3 = -1 := by
      unfold beta
      rw [conj_chi h]
      linear_combination (chi_trichotomy h _ h₃).resolve_left h3
    rw [ite_eq_right (mt (cube_iff h _ h₃).mpr h3)]
    rw [hb] at he
    have hf := congrArg (Int.cast : ℤ → ℂ) (ht.2 h3)
    apply Int.cast_injective (α:=ℂ)
    push_cast at hf ⊢
    linear_combination he - 2*hf

end
end CubicQuadruplets
