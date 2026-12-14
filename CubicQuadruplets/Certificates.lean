module

public import CubicQuadruplets.PrimeLaw
import Mathlib.Tactic.Ring

/-! # Point-order certificates and arithmetic witnesses -/
namespace CubicQuadruplets
public section

/-- Two multiples of a modulus wider than an interval coincide inside it. -/
theorem unique_multiple {a b L H r : ℕ} (ha : r ∣ a) (hb : r ∣ b)
    (hla : L ≤ a) (hua : a ≤ H) (hlb : L ≤ b) (hub : b ≤ H) (hr : H < L+r) : a=b := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have := Nat.le_of_dvd (by omega : 0 < b-a) (Nat.dvd_sub hb ha)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < a-b) (Nat.dvd_sub ha hb)
    omega

/-- A point of certified order determines the group cardinality within
an interval. For the Hasse interval take L=p+1−B and H=p+1+B. -/
theorem order_certificate {G : Type} [AddGroup G] [Finite G] (P : G) {r N L H : ℕ}
    (ht : r • P = 0) (hq : ∀ q : ℕ, q.Prime → q ∣ r → (r/q) • P ≠ 0)
    (hN : r ∣ N) (hm : L ≤ N ∧ N ≤ H) (hc : L ≤ Nat.card G ∧ Nat.card G ≤ H)
    (hr : H < L+r) : addOrderOf P = r ∧ Nat.card G = N := by
  have he := addOrderOf_eq_of_nsmul_and_div_prime_nsmul ht hq
  have hd := addOrderOf_dvd_natCard P
  rw [he] at hd
  exact ⟨he,unique_multiple hd hN hc.1 hc.2 hm.1 hm.2 hr⟩

/-- The good-reduction discriminants from Section 5. -/
theorem discriminants :
    -16*(4*(-99:ℤ)^3+27*414^2) = -2^14*3^6 ∧
    -16*(4*(-21:ℤ)^3+27*37^2) = 2^4*3^4 ∧
    -16*(4*(-2835:ℤ)^3+27*58158^2) = -2^14*3^11 := by decide

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- The ordinary witnesses and the three local traces used to exclude twists. -/
theorem small_traces :
    trace (-99:ZMod 5) 414 = -3 ∧ trace (-99:ZMod 7) 414 = -4 ∧
    trace (-21:ZMod 5) 37 = 3 ∧ trace (-21:ZMod 7) 37 = -1 ∧
    trace (-2835:ZMod 7) 58158 = -1 ∧ trace (-2835:ZMod 19) 58158 = 5 ∧
    trace (-99:ZMod 31) 414 = -4 ∧ trace (-21:ZMod 31) 37 = 5 ∧
    trace (-2835:ZMod 31) 58158 = -7 := by
  decide +kernel

/-- At the split prime 31 the squares of the traces and those of the
symmetric-square numerators are pairwise distinct. -/
theorem split_test :
    let a := trace (-99:ZMod 31) 414
    let b := trace (-21:ZMod 31) 37
    let c := trace (-2835:ZMod 31) 58158
    a^2 ≠ b^2 ∧ a^2 ≠ c^2 ∧ b^2 ≠ c^2 ∧
    (a^2-31)^2 ≠ (b^2-31)^2 ∧ (a^2-31)^2 ≠ (c^2-31)^2 ∧ (b^2-31)^2 ≠ (c^2-31)^2 := by
  obtain ⟨_,_,_,_,_,_,h₁,h₂,h₃⟩ := small_traces
  dsimp only
  rw [h₁,h₂,h₃]
  decide

end
end CubicQuadruplets
