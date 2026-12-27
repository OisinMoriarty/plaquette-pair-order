/-
FH.SH_Child: the records of the eight children in one step for a box with any prescribed actions near its faces (FH.Q_Child with `Rg` for `Rok`): well formed, balanced, even, regular on the internal faces, raw tiles of the box on the others.
No axioms, no `sorry`.
-/
import FH.SH_Inh
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
/-- everything that is fixed in one step -/
structure St (Pal : Palette) (P : Params) (Q : Box) (lam : Record) (J : ℕ) (f : E12 → ℤ) (N : LE → ℕ → ℕ × ℕ → ℤ) (M : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ) (u : E12 → ℝ) (Y : ℝ) (b : E12 → ZMod 2)
    (s : (mkD J N b).K → ℝ) (L : List Ev) : Prop where
  big : Big Q
  rok : Rg Q lam
  wid : Wid Q J
  hB : 0 < P.B
  s2 : 2 * (P.B : ℝ) ≤ Q.s
  hJ : J = lastLevel P.B (Q.s / 2)
  dat : Dat P Q lam J f N M u Y
  par : ∀ v, out b v = demp Q lam v
  tim : Tim (mkD J N b) Pal Q s
  isL : IsL (mkD J N b) Q s L
  cnt : Cnt Q J (mM J M)
variable {Pal : Palette} {P : Params} {Q : Box} {lam : Record} {J : ℕ} {f : E12 → ℤ} {N : LE → ℕ → ℕ × ℕ → ℤ} {M : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} {u : E12 → ℝ} {Y : ℝ} {b : E12 → ZMod 2} {s : (mkD J N b).K → ℝ} {L : List Ev}
/-- (R1) and standard ports on the internal faces -/
theorem St.reg (S : St Pal P Q lam J f N M u Y b s L) (v : V8) {g : Face} (hg : g ∉ IF v) : RegFace Pal P (ch Q v) (rq Pal Q lam J M b L v) g (uF u v g) := by
  have hg : ¬ tch v g := fun h => hg (mem_IF.2 h)
  have hJ : lastLevel P.B (ch Q v).s = J := by rw [ch_s]; exact S.hJ.symm
  have nt : ∀ {T : Tile}, T.f.temporal = true → ¬ tch v T.f → onTile (ch Q v) (rq Pal Q lam J M b L v) T = [] := fun {T} hT hn => by
    classical
    unfold onTile
    refine List.filter_eq_nil_iff.2 fun a ha => ?_
    simp only [decide_eq_true_eq]; rintro ⟨h1, -⟩
    rw [rc_acts] at ha
    rcases List.mem_append.1 ha with h | h
    · exact hn (h1 ▸ inh_face S.big S.rok v h)
    · obtain ⟨κ, i, -, rfl⟩ := new_face S.big S.wid S.tim S.isL h
      have : (Fc κ.1.1.1 i).temporal = true := by rw [← hT, ← h1]; rfl
      rw [Fc_lat] at this; simp at this
  refine ⟨fun hl T hT hTf => ?_, fun hl T hT hTf => ?_, fun T hT hTf => ?_⟩
  · rw [hJ] at hT
    obtain ⟨e, i, rfl, rfl, -⟩ := int_lat hg hl
    obtain ⟨tf, tj, k1, k2⟩ := T
    obtain ⟨t1, t2, t3⟩ := mem_tilesAt_D.1 hT
    simp only at hTf t1 t2 t3; subst hTf; subst t1
    exact std_int S.big S.rok S.wid S.tim S.isL e i ⟨k1, t2⟩ ⟨k2, t3⟩
  · rw [hJ] at hT
    obtain ⟨tf, tj, k1, k2⟩ := T
    obtain ⟨t1, t2, t3⟩ := mem_tilesAt_D.1 hT
    simp only at hTf t1 t2 t3; subst hTf; subst t1
    have := mw_std (π := mP b) (Pal := Pal) S.big S.wid S.cnt v.1 v.2.1 v.2.2 hl t2 t3
    cases tf <;> simp [Face.temporal] at hl <;> simp only [tch] at hg
    · rw [if_pos rfl, (wl1 ((f2 _).resolve_left hg)).1]; exact this
    · rw [if_neg (by simp), (wl0 ((f2 _).resolve_right hg)).2]; exact this
  · obtain ⟨tf, tj, k1, k2⟩ := T
    obtain ⟨t0, t1⟩ := mem_allTiles hT
    obtain ⟨-, t2, t3⟩ := mem_tilesAt_D.1 t1
    rw [hJ] at t0
    simp only at hTf t0 t2 t3; subst hTf
    have wd : (⟨tf, tj, k1, k2⟩ : Tile).width (ch Q v) = Q.s / 2 / 2 ^ tj := by unfold Tile.width; rw [ch_s]
    rw [wd]
    by_cases hl : tf.temporal = true
    · have np := np_mw (Pal := Pal) (π := mP b) S.big S.wid S.dat.aM S.cnt (fun q => rfl) v.1 v.2.1 v.2.2 hl t0 t2 t3
      have b4 := S.dat.bM (v.1, v.2.1) tj (k1, k2) t2 t3
      have ms := mR_eq S.big v.1 v.2.1 v.2.2 tf hl tj k1 k2
      have o := nt (T := ⟨tf, tj, k1, k2⟩) hl hg
      cases tf <;> simp [Face.temporal] at hl <;> simp only [tch] at hg
      · unfold flux; simp only; rw [o, (wl1 ((f2 _).resolve_left hg)).1, ms]
        have np : NP (ch Q v) (mW' Pal Q J M b) ⟨.tlo, tj, k1, k2⟩ = _ := np
        rw [np, ← abs_neg]; refine le_trans (le_of_eq ?_) b4; congr 1; simp [sumDn, uF]; ring
      · unfold flux; simp only; rw [o, (wl0 ((f2 _).resolve_right hg)).2, ms]
        have np : NP (ch Q v) (mW' Pal Q J M b) ⟨.thi, tj, k1, k2⟩ = _ := np
        rw [np]; refine le_trans (le_of_eq ?_) b4; congr 1; simp [sumDn, uF]
    · have hl : tf.temporal = false := by simpa using hl
      obtain ⟨e, i, rfl, rfl, hu⟩ := int_lat hg hl
      rw [hu, flux_int P S.big S.rok S.wid S.tim S.isL (N := N) S.dat.aN (fun e k => rfl) e i t0 t2 t3, mul_assoc, ← mul_sub, sg_abs]
      exact S.dat.bN e tj (k1, k2) t2 t3
/-- the children are exactly balanced -/
theorem St.net (S : St Pal P Q lam J f N M u Y b s L) (v : V8) : netCount (ch Q v) (rq Pal Q lam J M b L v) = 0 := by
  have h1 := S.dat.bal v
  have ns := new_sum S.big S.wid S.tim S.isL dnL (fun e i => -(sg i * f (lE e))) (fun e i => by
    have : ∀ k : Fin (2 ^ J) × Fin (2 ^ J), (((mkD J N b).lets (e, k)).map fun l => dnL (sw i l)).sum = -(sg i * N e J (k.1, k.2)) := fun k => by
      rw [(port_i i _).1]; unfold PD.lets; rw [port_dn]; simp only [mkD]; ring
    refine (Finset.sum_congr rfl fun k _ => this k).trans ?_
    beta_reduce
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← S.dat.rN e, ← addv_sum (S.dat.aN e) J, fin_range (2 ^ J) fun a b => N e J (a, b)]) v
  have cm := (cnt_mw (Pal := Pal) (π := mP b) S.big S.wid S.dat.aM S.cnt (fun q => rfl) v.1 v.2.1 v.2.2).1
  rw [S.dat.rM] at cm
  have cm : count (ch Q v).sites (mW' Pal Q J M b) = _ := cm
  have sa : sumDn (rq Pal Q lam J M b L v).acts = sumDn (inh Q lam v) + ((hv (ch Q v) L).map fun a => dnL (a.u.a, a.u.a')).sum := by
    unfold sumDn; rw [rc_acts, List.map_append, List.sum_append]; rfl
  unfold netCount
  rw [sa, ns]
  unfold out dem at h1
  simp only [lE, dE] at h1 ⊢
  rcases f2 v.2.2 with hc | hc
  · rw [(wl0 hc).1, (wl0 hc).2, cm]
    rw [if_pos hc, if_pos hc] at h1
    rcases f2 v.1 with ha | ha <;> rcases f2 v.2.1 with hb | hb <;> rw [ha, hb] at h1 ⊢ <;> simp [sg, hc] at h1 ⊢ <;> linarith
  · have hc' : ¬ v.2.2 = 0 := by rw [hc]; decide
    rw [(wl1 hc).1, (wl1 hc).2, cm]
    rw [if_neg hc', if_neg hc'] at h1
    rcases f2 v.1 with ha | ha <;> rcases f2 v.2.1 with hb | hb <;> rw [ha, hb] at h1 ⊢ <;> simp [sg, hc] at h1 ⊢ <;> linarith
theorem St.even (S : St Pal P Q lam J f N M u Y b s L) (v : V8) : netParity (ch Q v) (rq Pal Q lam J M b L v) = 0 := by
  have h1 := S.par v
  have z2 : ∀ x : ZMod 2, (if x = 1 then (1 : ZMod 2) else 0) = x := by decide
  have p0 : 0 < 2 ^ J := by positivity
  have ns := new_sum S.big S.wid S.tim S.isL dpL (fun e i => b (lE e)) (fun e i => by
    have : ∀ k : Fin (2 ^ J) × Fin (2 ^ J), (((mkD J N b).lets (e, k)).map fun l => dpL (sw i l)).sum = if k = (⟨0, p0⟩, ⟨0, p0⟩) then b (lE e) else 0 := fun k => by
      rw [(port_i i _).2]; unfold PD.lets; rw [port_dp]; simp only [mkD, decide_eq_true_eq]
      by_cases hk : k = (⟨0, p0⟩, ⟨0, p0⟩)
      · subst hk; simp only [true_and, if_true]; exact z2 _
      · rw [if_neg hk, if_neg]; rintro ⟨h2, -⟩
        simp only [Prod.mk.injEq] at h2; exact hk (Prod.ext (Fin.ext h2.1) (Fin.ext h2.2))
    refine (Finset.sum_congr rfl fun k _ => this k).trans ?_
    rw [Finset.sum_ite_eq' Finset.univ _ fun _ => b (lE e), if_pos (Finset.mem_univ _)]) v
  have cm := (cnt_mw (Pal := Pal) (π := mP b) S.big S.wid S.dat.aM S.cnt (fun q => rfl) v.1 v.2.1 v.2.2).2
  have cm : parity (ch Q v).sites (mW' Pal Q J M b) = b (2, v.1, v.2.1) := by
    refine cm.trans ?_
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 p0), Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 p0)]
    · simp [mP]
    · intro l _ hl; simp [mP, hl]
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [mP, hk]
  have sa : ((rq Pal Q lam J M b L v).acts.map fun a => a.u.dpar).sum = ((inh Q lam v).map fun a => a.u.dpar).sum + ((hv (ch Q v) L).map fun a => dpL (a.u.a, a.u.a')).sum := by
    rw [rc_acts, List.map_append, List.sum_append]; rfl
  unfold netParity
  rw [sa, ns]
  unfold out demp at h1
  have nn : ∀ x : ZMod 2, -x = x := by decide
  simp only [lE, dE, nn, ite_self] at h1 ⊢
  simp only [if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide)]
  rcases f2 v.2.2 with hc | hc
  · rw [(wl0 hc).1, (wl0 hc).2, cm]
    rw [if_pos hc] at h1
    have : ∀ a b c d e : ZMod 2, a + b + c = d + e → c - d - (e + (a + b)) = 0 := by decide
    exact this _ _ _ _ _ h1
  · have hc' : ¬ v.2.2 = 0 := by rw [hc]; decide
    rw [(wl1 hc).1, (wl1 hc).2, cm]
    rw [if_neg hc'] at h1
    have : ∀ a b c d e : ZMod 2, a + b + c = d + e → d - c - (e + (a + b)) = 0 := by decide
    exact this _ _ _ _ _ h1
/-- the outer faces are raw faces of the box -/
theorem St.raw (S : St Pal P Q lam J f N M u Y b s L) (v : V8) : RawEmb P.B Q lam (ch Q v) (rq Pal Q lam J M b L v) (IF v) (emb v) := by
  intro T hT hf
  have hf := mem_IF.1 hf
  obtain ⟨-, t1⟩ := mem_allTiles hT
  obtain ⟨-, t2, t3⟩ := mem_tilesAt_D.1 t1
  refine ⟨emb_mem S.hB S.s2 v hT, emb_f v T, emb_region S.big v t2 t3, emb_width v T, (on_raw S.big S.rok S.wid S.tim S.isL v hf t2 t3).symm, fun h => emb_sites S.big v h t2 t3, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [h] at hf; rw [(wl0 hf).1]
  · rw [h] at hf; rw [(wl1 hf).2]
theorem St.half (S : St Pal P Q lam J f N M u Y b s L) (v : V8) : ∀ a ∈ (rq Pal Q lam J M b L v).acts, a.f ∉ IF v → a.kind = .half := fun a ha hf => by
  rw [rc_acts] at ha
  rcases List.mem_append.1 ha with h | h
  · exact absurd (mem_IF.2 (inh_face S.big S.rok v h)) hf
  · obtain ⟨κ, i, -, rfl⟩ := new_face S.big S.wid S.tim S.isL h; rfl
theorem St.foot (S : St Pal P Q lam J f N M u Y b s L) (v : V8) : ∀ a ∈ (rq Pal Q lam J M b L v).acts, a.foot = faceFoot a.f a.u.x a.t := fun a ha => by
  rw [rc_acts] at ha
  rcases List.mem_append.1 ha with h | h
  · exact S.rok.foot a (mem_inh.1 h).1
  · obtain ⟨κ, i, -, rfl⟩ := new_face S.big S.wid S.tim S.isL h; rfl
/-- the depth below an outer face of the child is the depth below the face of the box -/
theorem depth_ch (h : Big Q) {v : V8} {g : Face} (hg : tch v g) (x : Site) (t : ℝ) : faceDepth (ch Q v) g x t = faceDepth Q g x t := by
  have X1 := ch_X1 h v; have X2 := ch_X2 h v; have x1 := ch_x1 (Q := Q) v; have x2 := ch_x2 (Q := Q) v
  have q1 := px0 Q; have q2 := px2 Q; have q3 := py0 Q; have q4 := py2 Q
  have t0 := ch_t0 (Q := Q) v; have t1 := ch_t1 (Q := Q) v; have T0 := pt0 Q; have T2 := pt2 Q
  cases g <;> simp only [tch] at hg <;> (try rw [hg] at X1) <;> (try rw [hg] at X2) <;> (try rw [hg] at x1) <;> (try rw [hg] at x2) <;> (try rw [hg] at t0) <;> (try rw [hg] at t1) <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at X1 X2 x1 x2 t0 t1 <;> simp only [faceDepth]
  · rw [x1, q1]
  · have : (((ch Q v).x1 : ℤ) : ℝ) + ((ch Q v).L1 : ℕ) = (Q.x1 : ℝ) + (Q.L1 : ℕ) := by exact_mod_cast X1.trans q2
    rw [this]
  · rw [x2, q3]
  · have : (((ch Q v).x2 : ℤ) : ℝ) + ((ch Q v).L2 : ℕ) = (Q.x2 : ℝ) + (Q.L2 : ℕ) := by exact_mod_cast X2.trans q4
    rw [this]
  · rw [t0, T0]
  · rw [t1, T2]
theorem half_depth {B : Box} {r : Record} (hw : WellFormed B r) {a : Action} (ha : a ∈ r.acts) (hk : a.kind = .half) : faceDepth B a.f a.u.x a.t = 0 := by
  obtain ⟨-, -, -, w4, w5⟩ := hw a ha
  have w5 := w5 (by rw [hk]; simp); have w4 := (w4 hk).1
  cases hf : a.f <;> rw [hf] at w4 w5 <;> first | exact absurd w4 (by decide) | skip
  all_goals have := w5.2 hk; unfold faceDepth; dsimp only; rw [this]; push_cast; ring
theorem St.wf (S : St Pal P Q lam J f N M u Y b s L) (v : V8) : WellFormed (ch Q v) (rq Pal Q lam J M b L v) := fun a ha => by
  rw [rc_acts] at ha
  have X1 := ch_X1 S.big v; have X2 := ch_X2 S.big v; have x1 := ch_x1 (Q := Q) v; have x2 := ch_x2 (Q := Q) v
  have q1 := px0 Q; have q2 := px2 Q; have q3 := py0 Q; have q4 := py2 Q
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨h1, h2⟩ := mem_inh.1 h
    have h3 := inh_face S.big S.rok v h
    obtain ⟨w1, w2, w3, w4, w5⟩ := S.rok.wf a h1
    refine ⟨h2.1, h2.2.1, h2.2.2, w4, fun hk => ?_⟩
    have w5 := w5 hk
    revert w5 h3
    cases a.f <;> simp only [tch] <;> intro h3 w5
    · exact ⟨w5.1, fun hh => by rw [w5.2 hh, x1, h3]; exact q1.symm⟩
    · exact ⟨w5.1, fun hh => by rw [w5.2 hh, X1, h3]; simp only [Fin.val_one, one_add_one_eq_two]; rw [q2]⟩
    · exact ⟨w5.1, fun hh => by rw [w5.2 hh, x2, h3]; exact q3.symm⟩
    · exact ⟨w5.1, fun hh => by rw [w5.2 hh, X2, h3]; simp only [Fin.val_one, one_add_one_eq_two]; rw [q4]⟩
    · exact w5
    · exact w5
  · obtain ⟨κ, i, hv, rfl⟩ := new_face S.big S.wid S.tim S.isL h
    have hl := S.tim.lay κ
    have hs := (site_ch S.big S.wid (τ := lo2 _ κ.1) κ.1.2.1.2 i v (by rw [hv, cv_c]; rfl)).2 hv
    refine ⟨hs, by rw [ch_t0, hv, cv_c]; exact hl.1, by rw [ch_t1, hv, cv_c]; exact hl.2, fun _ => ⟨Fc_lat _ _, port_abs (List.get_mem _ κ.2) i⟩, fun _ => ?_⟩
    have hv' := hv
    obtain ⟨⟨⟨d, p, q⟩, k1, k2⟩, r⟩ := κ
    unfold cv at hv
    rcases f2 d with rfl | rfl <;> rcases f2 i with rfl | rfl <;> simp only [if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide)] at hv <;>
      simp only [aK, actT, lo2, Fc, faceFoot, site, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide)] <;> refine ⟨trivial, fun _ => ?_⟩
    · rw [X1, hv]; simp
    · rw [x1, hv]; simp
    · rw [X2, hv]; simp
    · rw [x2, hv]; simp
theorem St.dep (S : St Pal P Q lam J f N M u Y b s L) (v : V8) : ∀ a ∈ (rq Pal Q lam J M b L v).acts, faceDepth (ch Q v) a.f a.u.x a.t ≤ 8 := fun a ha => by
  have ha' := ha
  rw [rc_acts] at ha
  rcases List.mem_append.1 ha with h | h
  · rw [depth_ch S.big (inh_face S.big S.rok v h)]; exact S.rok.dep a (mem_inh.1 h).1
  · have hk : a.kind = .half := by obtain ⟨κ, i, -, rfl⟩ := new_face S.big S.wid S.tim S.isL h; rfl
    rw [half_depth (S.wf v) ha' hk]; norm_num
end FH.QG.SH
