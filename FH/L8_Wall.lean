/-
Regular subdivision. Inherited crossing times miss the separating plane. New crossing sites are strictly interior in the parent box.
-/
import FH.Q_OpA2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.L8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ} {D : PD} {s : D.K → ℝ} {a : Face → ℝ}

theorem wall (hd : D1 P c) (hN : Near c Q) (hs : 2 * (P.B : ℝ) ≤ Q.s)
    (hfit : Pal.Fits P.B) (h : Regular Pal P Q lam a) : Rok Q lam := by
  have h8 := B8 hd
  have hB : 0 < P.B := by
    have : (0:ℝ) < P.B := by linarith
    exact_mod_cast this
  have w := wr_of hd hs hN rfl
  have fit : Pal.lo Pal.N ≤ Q.len / 2 ^ (lastLevel P.B (Q.s / 2) + 1) :=
    le_trans hfit (by linarith [w.len, w.lo])
  have feet : FeetOn Q lam := feetOn_of_wf lam h.wf fun b hb => by
    obtain ⟨hm, ha⟩ := List.mem_filter.1 hb
    rw [h.half b hm] at ha
    simp at ha
  refine ⟨h.wf, h.half, fun b hb he => ?_⟩
  let j := lastLevel P.B (Q.s / 2)
  obtain ⟨k, hk, l, hl, hfoot, -⟩ := tile_partition hN.1 b.f (j + 1) b.foot (feet b hb)
  have ht := ((h.wf b hb).2.2.2.1 (h.half b hb)).1
  have hmem : (⟨b.f,j+1,k,l⟩ : Tile) ∈ tilesAt (lastLevel P.B Q.s) := by
    rw [last_half hB hs]
    exact mem_tilesAt_D.2 ⟨rfl,hk,hl⟩
  obtain ⟨r, hr, h1, h2⟩ := ((h.face b.f).lat ht _ hmem rfl).2 b (List.mem_filter.2 ⟨hb, by simp [hfoot]⟩)
  change tplane Q (j + 1) l + Pal.lo r ≤ b.t at h1
  change b.t ≤ tplane Q (j + 1) l + Pal.lo r + Pal.len at h2
  have t := pt_J Q j 1
  have g := Pal.hgap
  rcases Nat.lt_or_ge l (2 ^ j * 1) with hle|hle
  · have hm := tplane_lt Q (j + 1) hle
    rw [t] at hm
    change Pal.lo Pal.N ≤ Q.len / 2 ^ (j + 1) at fit
    linarith [lo_mono Pal hr]
  · have hm := tplane_le Q (j + 1) hle
    rw [t] at hm
    linarith [lo_ge Pal r]

theorem interior (h : Big Q) (hw : Wid Q J) {τ : QG.LE × ℕ} (hk : τ.2 < 2 ^ J) (i : Fin 2) :
    let x := site Q J τ i
    Q.x1 < x.1 ∧ x.1 + 1 < Q.x1 + Q.L1 ∧ Q.x2 < x.2 ∧ x.2 + 1 < Q.x2 + Q.L2 := by
  have x1 := h.x 0 (by decide)
  have x2 := h.x 1 (by decide)
  have y1 := h.y 0 (by decide)
  have y2 := h.y 1 (by decide)
  norm_num only [zero_add, one_add_one_eq_two, px0, px2, py0, py2] at x1 x2 y1 y2
  have hi := i.2
  rcases f2 τ.1.1 with h0|h0
  · obtain ⟨h1,h2⟩ := inner_y h hw h0 hk
    simp only [site, if_pos h0]
    rcases f2 τ.1.2.1 with e|e <;> norm_num [e, py0, py2] at h1 h2 <;> omega
  · obtain ⟨h1,h2⟩ := inner_x h hw h0 hk
    simp only [site, h0, one_ne_zero, if_false]
    rcases f2 τ.1.2.1 with e|e <;> norm_num [e, px0, px2] at h1 h2 <;> omega

theorem disjoint (h : Big Q) (hw : Wid Q D.J) (hr : Rok Q lam)
    {b : Action} (hb : b ∈ lam.acts) (κ : D.K) (i : Fin 2) :
    b.u.x ≠ (aK D Q s i κ).u.x := by
  have hi := interior h hw (τ := lo2 D κ.1) κ.1.2.1.2 i
  intro he
  change b.u.x = site Q D.J (lo2 D κ.1) i at he
  dsimp only at hi
  rw [← he] at hi
  have ht := hr.tem hb
  have hh := hr.half b hb
  have hf := (hr.wf b hb).2.2.2.2 (by simp [hh])
  cases eq : b.f <;> simp [eq, Face.temporal, hh] at ht hf <;> omega

theorem spacing (h : Big Q) (hw : Wid Q D.J) (hr : Rok Q lam) (reg : Regular Pal P Q lam a)
    (ht : Tim D Pal Q s) {m : ℕ} (eq : Fin m ≃ D.K) (wm : Word) (v : V8) :
    (rc Q lam wm (lK Q s eq) v).acts.Pairwise fun b b' => b.u.x = b'.u.x → Pal.gap ≤ |b.t - b'.t| := by
  rw [rc_acts, List.pairwise_append]
  refine ⟨reg.site.sublist List.filter_sublist, new_pair h hw ht eq v fun κ κ' hne i i' h1 h2 hs =>
    gap_site h hw ht hne (h1.symm.trans h2) hs, fun b hb b' hb' he => ?_⟩
  obtain ⟨κ, i, -, rfl⟩ := new_face h hw ht (lK_isL eq) hb'
  exact absurd he (disjoint h hw hr (mem_inh.1 hb).1 κ i)

end FH.L8
