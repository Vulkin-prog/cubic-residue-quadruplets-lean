module

public import CubicQuadruplets.Certificates
import Mathlib.Tactic.Ring

/-! # Folding the independent full scans at the centre -/
namespace CubicQuadruplets
open Finset
open scoped Classical
public section

variable {p m : ℕ} [Fact p.Prime] {χ : ZMod p →*₀ ℂ}

/-- Up to sign, an exhaustive discrete-log orbit labels all nonzero sites.
Equality of the character labels agrees exactly with equality of the indices mod three. -/
theorem orbit_labels (h : Cubic χ) (g : ZMod p) (hg : g ≠ 0)
    (ho : ∀ x : ZMod p, x ≠ 0 → ∃ i : ℕ, x=g^i ∨ x= -(g^i)) {x y : ZMod p} {i j : ℕ}
    (hx : x=g^i ∨ x= -(g^i)) (hy : y=g^j ∨ y= -(g^j)) :
    χ x=χ y ↔ i%3=j%3 := by
  have hn : χ g ≠ 1 := by
    intro he
    obtain ⟨z,hz,hz'⟩ := h.2
    obtain ⟨k,hk⟩ := ho z hz
    rcases hk with rfl|rfl <;> simp [even_chi h,he] at hz'
  let u := Units.mk0 (χ g) ((map_ne_zero χ).mpr hg)
  have he : orderOf u = 3 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (Units.ext (by rw [Units.val_pow_eq_pow_val];exact h.1 _ hg))
      (fun he => hn (congrArg Units.val he))
  have hi : χ g ^ i = χ g ^ j ↔ i%3=j%3 := by
    change u.val^i = u.val^j ↔ _
    rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,Units.val_inj,
        pow_eq_pow_iff_modEq,he]
    rfl
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp only [even_chi h,map_pow,hi]

theorem reflect_start (h : Cubic χ) (z : ZMod p) :
    equalFour χ (-3-z) ↔ equalFour χ z := by
  rw [equalFour,equalFour,show -3-z+1= -(z+2) by ring,show -3-z+2= -(z+1) by ring,
      show -3-z+3= -z by ring,show -3-z= -(z+3) by ring]
  simp only [even_chi h]
  grind

/-- Count the windows in the first half twice, with exactly three central starts left over. -/
theorem half_count (h : Cubic χ) (hp : p=2*m+1) (hm : 3 ≤ m) :
    windows χ =
      2 * ((Ico 1 (m-2)).filter (fun i : ℕ => equalFour χ i)).card +
      ((Ico (m-2) (m+1)).filter (fun i : ℕ => equalFour χ i)).card := by
  classical
  let f (i : ℕ) := if equalFour χ i then 1 else (0:ℕ)
  have hr : ∑ i ∈ Ico 1 (m-2), f i = ∑ i ∈ Ico (m+1) (p-3), f i := by
    have hu := sum_Ico_reflect f 1 (m:=m-2) (n:=p-3) (by omega)
    rw [show p-3+1-(m-2)=m+1 by omega,show p-3+1-1=p-3 by omega] at hu
    rw [← hu]
    apply sum_congr rfl
    intro i hi
    have := mem_Ico.mp hi
    have hx : ((p-3-i:ℕ):ZMod p) = -3-i := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),ZMod.natCast_self]
      push_cast
      ring
    simp only [f,hx,reflect_start h]
  have hs : ∑ i ∈ Ico 1 (p-3), f i =
      2 * (∑ i ∈ Ico 1 (m-2), f i) + ∑ i ∈ Ico (m-2) (m+1), f i := by
    rw [← sum_Ico_consecutive f (show 1 ≤ m+1 by omega) (by omega),
        ← sum_Ico_consecutive f (show 1 ≤ m-2 by omega) (by omega),← hr]
    omega
  rw [show Ico 1 (p-3) = Icc 1 (p-4) by ext; simp; omega] at hs
  simpa only [windows,f,sum_boole,Nat.cast_id] using hs

end
end CubicQuadruplets
