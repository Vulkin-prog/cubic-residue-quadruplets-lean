module

public import CubicQuadruplets.Sectors
import Mathlib.Tactic.Ring

/-! # Exact four-residue correction -/
namespace CubicQuadruplets
open Finset
noncomputable section
@[expose] public section

variable {p : ℕ} [Fact p.Prime] {χ : ZMod p →*₀ ℂ}

/-- Expansion attached to a start position in the full field. -/
def start (χ : ZMod p →*₀ ℂ) (z : ZMod p) :=
  total (χ z) (χ (z+1)) (χ (z+2)) (χ (z+3))

theorem split_interval (hp : 3 < p) (f : ZMod p → ℂ) :
    ∑ z, f z = (∑ i ∈ Icc 1 (p-4), f i) + f 0 + f (-1) + f (-2) + f (-3) := by
  have he : ∑ z, f z = ∑ i ∈ range p, f i := by
    apply sum_bij' (fun z _ => (z.val : ℕ)) (fun (i : ℕ) _ => (i:ZMod p))
    · exact fun z _ => mem_range.mpr z.val_lt
    · exact fun _ _ => mem_univ _
    · exact fun z _ => ZMod.natCast_zmod_val z
    · exact fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi)
    · exact fun z _ => (congrArg f (ZMod.natCast_zmod_val z)).symm
  have hn (i : ℕ) (hi : i ≤ 3) : ((p-i:ℕ) : ZMod p) = -(i:ZMod p) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub]
  have hr : range (p-3) = insert 0 (Icc 1 (p-4)) := by ext i; simp; omega
  rw [he,show range p = range (p-3+1+1+1) by congr 1;omega,sum_range_succ,sum_range_succ,
    sum_range_succ,hr,sum_insert (by simp),show p-3+1+1=p-1 by omega,show p-3+1=p-2 by omega,
    hn 1 (by decide),hn 2 (by decide),hn 3 (by decide)]
  push_cast
  ring

theorem cast_nonzero {i : ℕ} (hi : 0 < i) (hl : i < p) : (i : ZMod p) ≠ 0 := by
  intro e
  have hv := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hl,ZMod.val_zero] at hv
  omega

theorem count_interval (hp : 3 < p) (h : Cubic χ) :
    ∑ i ∈ Icc 1 (p-4), start χ i = 27 * windows χ := by
  classical
  unfold windows
  rw [← sum_boole,mul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hx : (i:ZMod p) ≠ 0 := cast_nonzero (by omega) (by omega)
  have hn (j : ℕ) (hj : j ≤ 3) : (i:ZMod p)+j ≠ 0 := by
    rw [← Nat.cast_add]
    exact cast_nonzero (by omega) (by omega)
  have h₁ : (i:ZMod p)+1 ≠ 0 := by exact_mod_cast hn 1 (by decide)
  have h₂ : (i:ZMod p)+2 ≠ 0 := by exact_mod_cast hn 2 (by decide)
  have h₃ : (i:ZMod p)+3 ≠ 0 := by exact_mod_cast hn 3 (by decide)
  rw [start,ordinary_total h hx,match_chi h _ _ hx h₁,match_chi h _ _ hx h₂,
    match_chi h _ _ hx h₃]
  unfold equalFour
  split_ifs <;> norm_num <;> grind

/-- The excluded sites contribute eighteen per test. -/
theorem full_expansion (hp : 3 < p) (h : Cubic χ) :
    ∑ z, start χ z = 27 * windows χ + correction χ - 26 := by
  classical
  have h₂ : (2:ZMod p) ≠ 0 := by exact_mod_cast cast_nonzero (p:=p) (i:=2) (by decide) (by omega)
  have h₃ : (3:ZMod p) ≠ 0 := by exact_mod_cast cast_nonzero (p:=p) (i:=3) (by decide) (by omega)
  obtain ⟨h0,h3,h1,h2⟩ := missing_total h 2 3
  have e0 : start χ 0 = match3 1 (χ 2) * match3 1 (χ 3) := by simpa [start] using h0
  have e1 : start χ (-1) = 3*match3 1 (χ 2) := by
    rw [start,even_chi h,map_one,neg_add_cancel,map_zero,show -1+(2:ZMod p)=1 by ring,
      show -1+(3:ZMod p)=2 by ring,map_one,h1]
  have e2 : start χ (-2) = 3*match3 1 (χ 2) := by
    rw [start,even_chi h,show -2+(1:ZMod p)= -1 by ring,even_chi h,map_one,
      neg_add_cancel,map_zero,show -2+(3:ZMod p)=1 by ring,map_one,h2]
  have e3 : start χ (-3) = match3 1 (χ 2) * match3 1 (χ 3) := by
    rw [start,even_chi h,show -3+(1:ZMod p)= -2 by ring,even_chi h,
      show -3+(2:ZMod p)= -1 by ring,even_chi h,map_one,neg_add_cancel,map_zero,h3]
  have hu := match_chi h 1 2 one_ne_zero h₂
  have hv := match_chi h 1 3 one_ne_zero h₃
  simp only [map_one,eq_comm (a:=(1:ℂ))] at hu
  simp only [map_one,eq_comm (a:=(1:ℂ))] at hv
  rw [split_interval hp,count_interval hp h,e0,e1,e2,e3,hu,hv]
  unfold correction
  by_cases a : χ 2 = 1 <;> by_cases b : χ 3 = 1 <;> simp [a,b] <;> ring

end
end
end CubicQuadruplets
