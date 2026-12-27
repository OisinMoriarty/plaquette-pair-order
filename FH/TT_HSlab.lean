/-
TT: copy of FH.CY_HSlab with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Cellwise change of variables for slabs, including absence of a cut-time correction.
-/
import FH.TT_HJet
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.P FH.PA FH.PB FH.AR FH.CT
variable {d J n : ℕ} {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {x : Sl d}
  {c : Fin (J+1)} {j : Fin (n+1)} {u : Fin n → ℝ}
local notation "𝐘" => Ysy b ε hor d

variable {a : Board d} {w : (Ysy b ε hor d).V}
    {v : Fin n → (Ysy b ε hor d).V} {η : Sl d → Option b.Λ}

variable {Z : Finset (Sl d × Fin J)} {i : Fin J} {t : ℝ} {P : Params} {κ g : ℝ}

def slabShift (c : Fin (J+1)) (i : Fin J) : ℝ := ((advance c i).val:ℝ) - i.val

theorem slab_bounds (h : t ∈ slabS 1 i) : 0 ≤ t ∧ t < J := by
  simp only [slabS,mul_one,Set.mem_Ico] at h
  exact ⟨(Nat.cast_nonneg _).trans h.1,h.2.trans_le (by exact_mod_cast i.isLt)⟩

theorem slab_add (c : Fin (J+1)) (i : Fin J) (t : ℝ) :
    t + slabShift c i ∈ slabS 1 (advance c i) ↔ t ∈ slabS 1 i := by
  simp only [slabS,mul_one,Set.mem_Ico,slabShift]
  constructor <;> intro h <;> constructor <;> linarith

theorem slab_turn (c : Fin (J+1)) (h : t ∈ slabS 1 i) : turn c t = t + slabShift c i := by
  simp only [slabS,mul_one,Set.mem_Ico] at h
  rw [slabShift,advance_val]
  by_cases hh : i.val < c.val
  · have h₀ : t < c.val := h.2.trans_le (by exact_mod_cast hh)
    rw [if_pos hh,turn,if_pos h₀,Nat.cast_add];ring
  have h₀ := (Nat.cast_le (α:=ℝ)).mpr (not_lt.mp hh)
  rw [if_neg hh,turn,if_neg (not_lt.mpr (h₀.trans h.1)),Nat.cast_sub (not_lt.mp hh)]
  ring

theorem Orbit.slab (h : Orbit a c ω ν) (hD : D.Good) (x : Sl d) (i : Fin J) :
    volume (Fset 1 ν (a.site x) (advance c i)) = volume (Fset 1 ω x i) := by
  have e : (fun t => t + slabShift c i) ⁻¹' Fset 1 ν (a.site x) (advance c i) =
      Fset 1 ω x i := by
    ext t
    simp only [Fset,Set.mem_preimage,Set.mem_setOf_eq,slab_add]
    by_cases ht : t ∈ slabS 1 i
    · rw [← slab_turn c ht,h.value hD (slab_bounds ht)]
    simp [ht]
  rw [← e,measure_preimage_add_right]

theorem Orbit.vertex_foot (h : Orbit a c ω ν) (hD : D.Good) (x : Sl d) (i : Fin J)
    (he : ∃ k, x ∈ 𝐘.X (ω.1.2.1 k).1 ∧ ω.2 k ∈ slabS 1 i) :
    ∃ j, a.site x ∈ 𝐘.X (ν.1.2.1 j).1 ∧ ν.2 j ∈ slabS 1 (advance c i) := by
  obtain ⟨q,hq⟩ := h.matching hD
  obtain ⟨k,hx,ht⟩ := he
  refine ⟨q k,?_,?_⟩
  · rw [(hq k).2.footprint hD rfl]
    exact Finset.mem_image_of_mem _ hx
  rw [(hq k).1,slab_turn c ht,slab_add]
  exact ht

#print axioms Orbit.slab
end FH.CY.GT
