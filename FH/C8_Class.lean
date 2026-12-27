/-
Every wall is inherited from the outside, touches the core, or is shared by two shell cells.
-/
import FH.C8_Select
import FH.C8_Balance
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}


def Loose (k : ℕ) (u : N3) (f : Face) : Prop := free (2^k) (axis f) (QG.SH.B.plane u f)
@[simp] theorem rim_fh (d : Fin 3) : Rim n u (fh d) ↔ u d + 1 = n := by simp [Rim]
@[simp] theorem rim_fl (d : Fin 3) : Rim n u (fl d) ↔ u d = 0 := by simp [Rim]
@[simp] theorem touch_fh (d : Fin 3) :
    Touch k u (fh d) ↔ u d = 1 ∧ ∀ i ≠ d, 2 ≤ u i ∧ u i < 2^k-2 := by simp [Touch]
@[simp] theorem touch_fl (d : Fin 3) :
    Touch k u (fl d) ↔ u d = 2^k-2 ∧ ∀ i ≠ d, 2 ≤ u i ∧ u i < 2^k-2 := by simp [Touch]
@[simp] theorem loose_fh (d : Fin 3) : Loose k u (fh d) ↔ (d, u) ∈ seams (2^k) := by simp [Loose, free_nx]
@[simp] theorem loose_fl (d : Fin 3) : Loose k u (fl d) ↔ free (2^k) d u := by simp [Loose]

theorem Touch.fixed (h : Touch k u f) (hn : 5 ≤ 2^k) : ¬ Loose k u f := by
  obtain ⟨d, rfl|rfl⟩ := QG.SH.B.repr f
  · rw [loose_fh,mem_seams]
    intro he
    apply (mem_sdiff.mp he.2).2
    rw [touch_fh] at h
    apply mem_inner.mpr
    intro i
    by_cases hi : i = d
    · subst i;dsimp only;rw [nx_s,h.1];omega
    · rw [nx_n hi];exact h.2 i hi
  · rw [loose_fl,free_iff]
    intro he
    apply (mem_sdiff.mp he.2.1).2
    rw [touch_fl] at h
    apply mem_inner.mpr
    intro i
    by_cases hi : i = d
    · subst i;rw [pv_s];omega
    · rw [pv_n hi];exact h.2 i hi

theorem Rim.fixed (h : Rim (2^k) u f) : ¬ Loose k u f := by
  obtain ⟨d, rfl|rfl⟩ := QG.SH.B.repr f
  · rw [loose_fh,mem_seams]
    intro he
    have := (mem_skin.mp he.2).1 d
    rw [nx_s,(rim_fh d).mp h] at this
    omega
  · rw [loose_fl,free_iff,rim_fl] at *
    omega

theorem which_face (hn : 5 ≤ 2^k) (hu : u ∈ skin (2^k)) (f : Face) :
    Rim (2^k) u f ∨ Touch k u f ∨ Loose k u f := by
  by_cases hr : Rim (2^k) u f
  · exact Or.inl hr
  by_cases hs : Loose k u f
  · exact Or.inr (Or.inr hs)
  refine Or.inr (Or.inl ?_)
  obtain ⟨h1, j, hj⟩ := mem_skin.1 hu
  obtain ⟨d, rfl | rfl⟩ := QG.SH.B.repr f
  · rw [loose_fh, mem_seams] at hs
    dsimp only at hs
    rw [rim_fh] at hr
    have hi : QF.nx d u ∈ inner (2^k) := by
      by_contra hh
      refine hs ⟨hu, mem_sdiff.2 ⟨mem_cel.2 fun i => ?_, hh⟩⟩
      by_cases h : i = d
      · subst i; rw [nx_s]; have := h1 d; omega
      · rw [nx_n h]; exact h1 i
    have h2 (i) (he : i ≠ d) : 2 ≤ u i ∧ u i < 2^k-2 := by
      have := mem_inner.1 hi i; rw [nx_n he] at this; omega
    refine (touch_fh _).2 ⟨?_, h2⟩
    by_cases h : j = d
    · subst j; have e := mem_inner.mp hi d; rw [nx_s] at e; omega
    · have := h2 j h; omega
  · rw [loose_fl, free_iff] at hs
    rw [rim_fl] at hr
    have hi : QF.pv d u ∈ inner (2^k) := by
      by_contra hh
      refine hs ⟨by omega, mem_sdiff.2 ⟨mem_cel.2 fun i => ?_, hh⟩, hu⟩
      by_cases h : i = d
      · subst i; rw [pv_s]; have := h1 d; omega
      · rw [pv_n h]; exact h1 i
    have h2 (i) (he : i ≠ d) : 2 ≤ u i ∧ u i < 2^k-2 := by
      have := mem_inner.1 hi i; rw [pv_n he] at this; omega
    refine (touch_fl _).2 ⟨?_, h2⟩
    by_cases h : j = d
    · subst j; have e := mem_inner.mp hi d; rw [pv_s] at e; have := h1 d; omega
    · have := h2 j h; omega

end FH.C8
#print axioms FH.C8.which_face
