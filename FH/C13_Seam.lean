/-
The cut torus has only boundary prescribed units. The geometry uses the proof of recT_unr.
-/
import FH.C13_Box
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FHG FH.RiskC FH.R4
variable {L Ml : List Ev}

theorem seam_depth {d : ℕ} (hd : 2 ≤ d) (w : Word) {L : List Ev} (h : ∀ y ∈ L, okT d y.2 ∧ Wr d y.2 ∧ 0 < y.1 ∧ y.1 < d) : ∀ a ∈ (recT d w L).acts, a.kind = .half ∧ a.u.x ∈ (tbox d d).sites ∧
  (tbox d d).t0 < a.t ∧ a.t < (tbox d d).t1 ∧ ∃ f, faceDepth (tbox d d) f a.u.x a.t ≤ 8 := by
  intro a ha
  obtain ⟨⟨t, e⟩, hy, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨ok, hw, t0, t1⟩ := h _ hy
  obtain ⟨x, o, a1, b, a', b', he, hx, hn⟩ := wr_move ok hw
  dsimp only at he t0 t1; subst he
  have q1 : (tbox d d).t1 = d := by simp [tbox, Box.t1, show 0 < d by omega]
  have hx' := (mem_bx (d := d) x).1 hx
  have hn' : ¬ ((0 ≤ (FH.nbr x o).1 ∧ (FH.nbr x o).1 < d) ∧ (0 ≤ (FH.nbr x o).2 ∧ (FH.nbr x o).2 < d)) := fun h => hn ((mem_bx _).2 h)
  have rb := red_bx (d := d) (by omega) (FH.nbr x o)
  simp only [hvT, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine ⟨rfl, hx, t0, by rw [q1]; exact t1, if o then .x1hi else .x2hi, ?_⟩
    cases o
    · have : (d:ℤ) ≤ x.2 + 1 := by simp only [FH.nbr, Bool.false_eq_true, if_false] at hn'; omega
      have : (d:ℝ) ≤ x.2 + 1 := by exact_mod_cast this
      simp only [Bool.false_eq_true, if_false, faceDepth, tbox, Int.cast_zero]; linarith
    · have : (d:ℤ) ≤ x.1 + 1 := by simp only [FH.nbr, if_true] at hn'; omega
      have : (d:ℝ) ≤ x.1 + 1 := by exact_mod_cast this
      simp only [if_true, faceDepth, tbox, Int.cast_zero]; linarith
  · refine ⟨rfl, rb, t0, by rw [q1]; exact t1, if o then .x1lo else .x2lo, ?_⟩
    cases o
    · have : x.2 + 1 = d := by simp only [FH.nbr, Bool.false_eq_true, if_false] at hn'; omega
      simp [faceDepth, tbox, redT, FH.nbr, this]
    · have : x.1 + 1 = d := by simp only [FH.nbr, if_true] at hn'; omega
      simp [faceDepth, tbox, redT, FH.nbr, this]
theorem seam_source (hd : 2 ≤ d) (w : Word)
    (h : ∀ y ∈ L, okT d y.2 ∧ Wr d y.2 ∧ 0 < y.1 ∧ y.1 < d) :
    Sources (tbox d d) (recT d w L).timed [] := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,u,t,s,f,l⟩ := seam_depth hd w h b hb
  exact ⟨b.u,rfl,u,t,s,.inl (cap_mem u ⟨t,s⟩ l)⟩

theorem seam_unwrap (ok : ∀ y ∈ Ml, okT d y.2) (hM : ∀ y ∈ Ml, ¬ Wr d y.2) :
    ∀ y ∈ Ml, y.2.ok (tbox d d).sites := by
  intro y hy
  have h1 := ok y hy
  have h2 := hM y hy
  unfold Wr at h2
  push_neg at h2
  cases h : y.2 with
  | move x o a b a' b' => rw [h] at h1 h2; exact ⟨h1.1, h2 ⟨FH.nbr x o, b, b'⟩ (by simp [FreeEvent.units]), h1.2⟩
  | pin x a a' => rw [h] at h1; exact ⟨h1.1, h1.2⟩

#print axioms seam_source
end FH.C13
