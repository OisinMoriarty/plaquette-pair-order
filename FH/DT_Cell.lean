/-
FH.DT_Cell: the record of FH.DT_Rec has all clauses of `CellRecOk` except (D9) and the cost of the intervals (l. 3297-3300): bounds of D.10.3 with `q'/2` for every choice of the half times (`cell_fb`), section fluxes of D.10.1
with the velocity of the history (`cell_sect`), together `cell_ok`. No axioms, no `sorry`.
-/
import FH.DT_Rec
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.KQ
section
variable {m n k l : ℕ} {y : Site × ℝ} {w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {s : Fin k → ℝ} {e1 : Fin k → FreeEvent} {t : Fin l → ℝ} {e2 : Fin l → FreeEvent} (hm : 0 < m)
  (C : Cfg0 m y ts ev s e1 t e2) {κ : Fin k → ℕ} (sep : ∀ j i, ts i ≠ s j → 100 * ((2 : ℝ) ^ κ j)⁻¹ ≤ |rr m y.2 (ts i) - rr m y.2 (s j)|)
/-- labels of the half-actions -/
def lU (m : ℕ) (y : Site × ℝ) (e1 : Fin k → FreeEvent) (i : Fin k × Bool) : Unit1 :=
  let e := mkE m y 0 0 (e1 i.1); if i.2 then ⟨e.xhi, e.a, e.a'⟩ else ⟨e.xlo, e.b, e.b'⟩
def lF (m : ℕ) (y : Site × ℝ) (e1 : Fin k → FreeEvent) (i : Fin k × Bool) : Face :=
  let e := mkE m y 0 0 (e1 i.1); if i.2 then e.fhi else e.flo
def lC (m : ℕ) (y : Site × ℝ) (e1 : Fin k → FreeEvent) (i : Fin k × Bool) : ℝ :=
  let e := mkE m y 0 0 (e1 i.1); if e.hor then ((lU m y e1 i).x.2 : ℝ) else ((lU m y e1 i).x.1 : ℝ)
def lI (k : ℕ) : List (Fin k × Bool) := (List.ofFn fun j : Fin k => (j, true)) ++ List.ofFn fun j : Fin k => (j, false)
theorem data_mv (wr : Word) (α β : Fin k → ℝ) : ((mkR m y wr s e1 κ).data α β).acts = (lI k).map (mvA (lU m y e1) (lF m y e1) (lC m y e1) fun i => if i.2 then α i.1 else β i.1) := by
  unfold CellRec.data mkR lI; dsimp only
  rw [List.map_append, List.map_ofFn, List.map_ofFn]
  congr 2
  · funext j
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mkE_sites (m := m) (y := y) (s := s j) (κ := κ j) (e := e1 j)
    simp only [Function.comp, CutEv.actHi, CutEv.fhi, mvA, lU, lF, lC, h1, h3, h4, h7, if_true]
    cases (mkE m y 0 0 (e1 j)).hor <;> rfl
  · funext j
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mkE_sites (m := m) (y := y) (s := s j) (κ := κ j) (e := e1 j)
    simp only [Function.comp, CutEv.actLo, CutEv.flo, mvA, lU, lF, lC, h2, h5, h6, h7, Bool.false_eq_true, if_false]
    cases (mkE m y 0 0 (e1 j)).hor <;> rfl
include C sep in
theorem cell_mov (hm2 : 2 ≤ m) {P : Params} {CH a : ℝ} (hq : ∀ j, ((2 : ℝ) ^ κ j)⁻¹ ≤ qpr P m / 200) (fb : FaceBounds P CH a m (qpr P m) (cutBox m hm y) (cutRec m y (tH w ts ev))) {wr : Word} {α β : Fin k → ℝ}
    (ha : α ∈ (mkR m y wr s e1 κ).times) (hb : β ∈ (mkR m y wr s e1 κ).times) :
    Mov P (qpr P m) (cutBox m hm y) (lI k) (lF m y e1) (fun i => rr m y.2 (s i.1)) fun i => if i.2 then α i.1 else β i.1 := by
  have q0 : 0 < qpr P m := Real.exp_pos _
  have D := C.ofmid hm sep ha hb
  have pr : (cutRec m y (tH w ts ev)).acts.Perm ((lI k).map (mvA (lU m y e1) (lF m y e1) (lC m y e1) fun i => rr m y.2 (s i.1))) := by
    have := C.acts_perm w wr κ
    rw [data_mv] at this
    simpa using this
  refine ⟨q0, fun i => ?_, fun i hi K hK => ?_, fun i hi => ?_, fun i hi j hj h => ?_, ?_⟩
  · unfold lF CutEv.fhi CutEv.flo; dsimp only; split_ifs <;> rfl
  · exact fb.plane _ (pr.mem_iff.2 (List.mem_map_of_mem hi)) K hK
  · have h1 := hq i.1
    have h2 := D.ha i.1; have h3 := D.hb i.1
    split_ifs <;> linarith
  · obtain ⟨i0, h1, -⟩ := C.sx i.1; obtain ⟨j0, h2, -⟩ := C.sx j.1
    have hl := D.hl hm2
    have key : ∀ (i : Fin k × Bool) (i0 : Fin n), ts i0 = s i.1 → ∃ x, psi m y ts ev s e1 α β i0 x = if i.2 then α i.1 else β i.1 := fun i i0 h => by
      obtain ⟨j, b⟩ := i
      cases b
      · refine ⟨(mkE m y 0 0 (e1 j)).xlo, ?_⟩; rw [D.psi_s h.symm, if_neg (hl j)]; rfl
      · refine ⟨(mkE m y 0 0 (e1 j)).xhi, ?_⟩; rw [D.psi_s h.symm, if_pos rfl]; rfl
    obtain ⟨x, hx⟩ := key i i0 h1; obtain ⟨x', hx'⟩ := key j j0 h2
    have g := D.gap98 (i := i0) (i' := j0) (by rw [h1, h2]; exact h) x x'
    rwa [hx, hx', h1, h2] at g
  · have inj : ∀ j j' : Fin k, j ≠ j' → rr m y.2 (s j) ≠ rr m y.2 (s j') := fun j j' h e => by
      obtain ⟨i0, h1, -⟩ := C.sx j; obtain ⟨j0, h2, -⟩ := C.sx j'
      rw [← h1, ← h2] at e
      have := C.rr_inj e; subst this
      exact h (C.sm.injective (h1.symm.trans h2))
    unfold lI
    rw [List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
    refine ⟨fun j j' h _ => inj j j' h.ne, fun j j' h _ => inj j j' h.ne, fun a ha b hb h => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha; obtain ⟨j', rfl⟩ := List.mem_ofFn.1 hb
    refine inj j j' ?_
    rintro rfl
    revert h; unfold lF CutEv.fhi CutEv.flo; dsimp only; cases (mkE m y 0 0 (e1 j)).hor <;> simp
include C sep in
/-- bounds and fluxes for every choice of the half times -/
theorem cell_all (hm2 : 2 ≤ m) {P : Params} {CH a : ℝ} (hq : ∀ j, ((2 : ℝ) ^ κ j)⁻¹ ≤ qpr P m / 200) (fb : FaceBounds P CH a m (qpr P m) (cutBox m hm y) (cutRec m y (tH w ts ev))) {α β : Fin k → ℝ}
    (ha : α ∈ (mkR m y (cutWord m y (tH w ts ev)) s e1 κ).times) (hb : β ∈ (mkR m y (cutWord m y (tH w ts ev)) s e1 κ).times) :
    FaceBounds P CH a m (qpr P m / 2) (cutBox m hm y) ((mkR m y (cutWord m y (tH w ts ev)) s e1 κ).data α β) ∧
    ∀ f : Face, flux P (cutBox m hm y) ((mkR m y (cutWord m y (tH w ts ev)) s e1 κ).data α β) ⟨f, 0, 0, 0⟩ = flux P (cutBox m hm y) (cutRec m y (tH w ts ev)) ⟨f, 0, 0, 0⟩ := by
  have M := cell_mov hm C sep hm2 hq fb ha hb
  have pr : (cutRec m y (tH w ts ev)).acts.Perm ((lI k).map (mvA (lU m y e1) (lF m y e1) (lC m y e1) fun i => rr m y.2 (s i.1))) := by
    have := C.acts_perm w (cutWord m y (tH w ts ev)) κ
    rw [data_mv] at this
    simpa using this
  have pr' := List.Perm.of_eq (data_mv (s := s) (e1 := e1) (m := m) (y := y) (κ := κ) (cutWord m y (tH w ts ev)) α β)
  refine ⟨M.fb pr pr' rfl rfl (by show (0 : ℝ) ≤ (m : ℝ); positivity) fb, fun f => M.flux pr pr' rfl rfl ?_⟩
  refine Finset.mem_biUnion.2 ⟨0, by simp, Finset.mem_image.2 ⟨(f, 0, 0), by simp, rfl⟩⟩
include C sep in
/-- **the clauses of `CellRecOk`** -/
theorem cell_ok (hd : b₀ ∣ m) {S : State} {CH a ε : ℝ} (a0 : a ≠ 0) (hr : run (bT m ts ev) w = some w) (hq : ∀ j, ((2 : ℝ) ^ κ j)⁻¹ ≤ qpr S.P m / 200)
    (fb : FaceBounds S.P CH a m (qpr S.P m) (cutBox m hm y) (cutRec m y (tH w ts ev))) (sh : ∑ j, κ j * Real.log 2 ≤ ε * (a ^ 2 * (m : ℝ) ^ 3))
    (d9 : ∀ α ∈ (mkR m y (cutWord m y (tH w ts ev)) s e1 κ).times, ∀ β ∈ (mkR m y (cutWord m y (tH w ts ev)) s e1 κ).times, lower (S.P.p * (m : ℝ) ^ 3 - (CH + ε) * (a ^ 2 * (m : ℝ) ^ 3))
      (kernelNo S.P (PhiDel S.Φ (cutBox m hm y)) (cutBox m hm y) ((mkR m y (cutWord m y (tH w ts ev)) s e1 κ).data α β) (mkR m y (cutWord m y (tH w ts ev)) s e1 κ).forbidden)) :
    CellRecOk S CH a ε m hm (velT S.P a m (tH w ts ev)) (mkR m y (cutWord m y (tH w ts ev)) s e1 κ) := by
  have hm2 : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd hm hd)
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun i => ?_, fun i j h => C.disj hm sep i j h, ?_, d9, fun α ha β hb => (cell_all hm C sep hm2 hq fb ha hb).1, fun α ha β hb f => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := C.faces hm i (s' := s i) (κ := κ i)
    exact ⟨h1, h2, h3, h4, h5, h6, C.dyad hm sep i⟩
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) sh
    show Real.log (1 / (mkE m y (s i) (κ i) (e1 i)).len) = _
    rw [mkE_len, one_div, inv_inv, Real.log_pow]
  · refine ((cell_all hm C sep hm2 hq fb ha hb).2 f).trans ?_
    have y0 : liftR m 0 y.2 = y.2 := by
      unfold liftR; rw [sub_zero, show ⌊y.2 / m⌋ = 0 from Int.floor_eq_zero_iff.2 ⟨div_nonneg C.y0 m0.le, (div_lt_one m0).2 C.y1⟩]; simp
    have := d101 S.P m hm hd (tH w ts ev) (fun e he => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 he
      obtain ⟨x, o, a, b, a', b', h1, h2, h3⟩ := C.mv i
      exact ⟨(C.rng i).1, (C.rng i).2, x, o, a, b, a', b', h1, by rw [cube_sites hd hm]; exact h2, h3⟩)
      (by unfold tH; rw [List.map_ofFn]; exact List.nodup_ofFn.2 C.mono.injective)
      ⟨w, by rw [timed_bT C.mono C.mv]; exact hr, fun _ _ => rfl⟩ y (fun e he => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 he; rw [y0]; exact C.ne i) f
    rw [this]
    unfold velT
    cases f <;> simp only [Face.dot] <;> field_simp
end
end FH.DT
#print axioms FH.DT.cell_ok
