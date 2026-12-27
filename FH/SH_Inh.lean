/-
FH.SH_Inh: one step of the coarse grid of Lemma D.20 (l. 3509 of v27) for a box with ANY prescribed actions near its faces: half-actions, caps (depth at most 8) and added actions (depth at most 4). First part:
each action lies in exactly one of the eight children, on an outer face of it. This is FH.Q_Inh without the hypothesis "all actions are half-actions". No axioms, no `sorry`.
-/
import FH.Q_OpA
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {Q : Box} {lam : Record}
/-- what is used of the record: actions of any kind within depth 8 of their face, the foot is the orthogonal one, no action at the middle time -/
structure Rg (Q : Box) (lam : Record) : Prop where
  wf : WellFormed Q lam
  foot : ∀ a ∈ lam.acts, a.foot = faceFoot a.f a.u.x a.t
  dep : ∀ a ∈ lam.acts, faceDepth Q a.f a.u.x a.t ≤ 8
  tm : ∀ a ∈ lam.acts, a.t ≠ pt Q 1
  len : 16 < Q.len
theorem root_t (h : Big Q) (v : V8) (r : ℝ × ℝ) : (r ∈ (⟨.tlo, 0, 0, 0⟩ : Tile).region (ch Q v) ↔ ((px Q v.1 : ℝ) ≤ r.1 ∧ r.1 < px Q (v.1 + 1)) ∧ (py Q v.2.1 : ℝ) ≤ r.2 ∧ r.2 < py Q (v.2.1 + 1)) ∧
    (r ∈ (⟨.thi, 0, 0, 0⟩ : Tile).region (ch Q v) ↔ ((px Q v.1 : ℝ) ≤ r.1 ∧ r.1 < px Q (v.1 + 1)) ∧ (py Q v.2.1 : ℝ) ≤ r.2 ∧ r.2 < py Q (v.2.1 + 1)) := by
  have a1 := ch_X1 h v; have a2 := ch_X2 h v
  refine ⟨?_, ?_⟩ <;>
    simp only [Tile.region, ivl1, ivl2, xplane, if_true, zero_add, one_ne_zero, if_false, a1, a2, Set.mem_prod, Set.mem_Ico] <;> exact Iff.rfl
/-- **an action lies in the child `v` iff its face is a face of `v` and its foot is on it** -/
theorem inB_iff (h : Big Q) (hR : Rg Q lam) {a : Action} (ha : a ∈ lam.acts) (v : V8) : inB (ch Q v) a ↔ tch v a.f ∧ a.foot ∈ (⟨a.f, 0, 0, 0⟩ : Tile).region (ch Q v) := by
  obtain ⟨w1, w2, w3, -, -⟩ := hR.wf a ha
  have w5 := hR.foot a ha
  have hd := hR.dep a ha
  have hm := hR.tm a ha
  have a0 := h.x 0 (by norm_num); have a1 := h.x 1 (by norm_num); have b0 := h.y 0 (by norm_num); have b1 := h.y 1 (by norm_num)
  simp only [zero_add, one_add_one_eq_two] at a0 a1 b0 b1
  have T0 := pt0 Q; have T1 := pt1 Q; have T2 := pt2 Q; have hl := hR.len
  have ht1 : Q.t1 = Q.t0 + Q.len := rfl
  obtain ⟨r1, r2, r3, r4⟩ := root_x h v a.foot
  obtain ⟨r5, r6⟩ := root_t h v a.foot
  have tt : (pt Q v.2.2 < a.t ∧ a.t < pt Q (v.2.2 + 1)) ↔ (pt Q v.2.2 ≤ a.t ∧ a.t < pt Q (v.2.2 + 1)) := by
    refine and_congr_left fun _ => ⟨le_of_lt, fun h' => lt_of_le_of_ne h' fun e => ?_⟩
    rcases f2 v.2.2 with h2 | h2 <;> rw [h2] at e <;> simp only [Fin.val_zero, Fin.val_one] at e
    · rw [T0] at e; linarith
    · exact hm e.symm
  have q1 := px0 Q; have q2 := px2 Q; have q3 := py0 Q; have q4 := py2 Q
  rw [mem_Q] at w1
  unfold inB
  rw [mem_ch h, ch_t0, ch_t1, tt]
  cases hf' : a.f with
  | tlo =>
    rw [hf'] at w5 hd; simp only [faceDepth, faceFoot] at w5 hd
    rw [r5, w5]; simp only [Int.cast_le, Int.cast_lt, tch]
    rcases f2 v.2.2 with h1 | h1 <;> rw [h1] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    · have : pt Q 0 ≤ a.t ∧ a.t < pt Q 1 := ⟨by linarith, by linarith⟩
      exact ⟨fun h => ⟨trivial, h.1⟩, fun h => ⟨h.2, this⟩⟩
    · have : ¬ (pt Q 1 ≤ a.t) := by intro; linarith
      exact ⟨fun h => absurd h.2.1 this, fun h => absurd h.1 (by decide)⟩
  | thi =>
    rw [hf'] at w5 hd; simp only [faceDepth, faceFoot] at w5 hd
    rw [r6, w5]; simp only [Int.cast_le, Int.cast_lt, tch]
    rcases f2 v.2.2 with h1 | h1 <;> rw [h1] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    · have : ¬ (a.t < pt Q 1) := by intro; linarith
      exact ⟨fun h => absurd h.2.2 this, fun h => absurd h.1 (by decide)⟩
    · have : pt Q 1 ≤ a.t ∧ a.t < pt Q 2 := ⟨by linarith, by linarith⟩
      exact ⟨fun h => ⟨trivial, h.1⟩, fun h => ⟨h.2, this⟩⟩
  | x1lo =>
    rw [hf'] at w5 hd; simp only [faceDepth, faceFoot] at w5 hd
    have hd : a.u.x.1 ≤ Q.x1 + 8 := by have : (a.u.x.1 : ℝ) ≤ Q.x1 + 8 := by linarith
                                       exact_mod_cast this
    rw [r1, w5]; simp only [Int.cast_le, Int.cast_lt, tch]
    rcases f2 v.1 with h1 | h1 <;> rw [h1] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    · have : px Q 0 ≤ a.u.x.1 ∧ a.u.x.1 < px Q 1 := by omega
      exact ⟨fun h => ⟨trivial, h.1.2, h.2⟩, fun h => ⟨⟨this, h.2.1⟩, h.2.2⟩⟩
    · have : ¬ (px Q 1 ≤ a.u.x.1) := by omega
      exact ⟨fun h => absurd h.1.1.1 this, fun h => absurd h.1 (by decide)⟩
  | x1hi =>
    rw [hf'] at w5 hd; simp only [faceDepth, faceFoot] at w5 hd
    have hd : Q.x1 + Q.L1 - 1 - 8 ≤ a.u.x.1 := by have : (Q.x1 : ℝ) + Q.L1 - 1 - 8 ≤ a.u.x.1 := by linarith
                                                  exact_mod_cast this
    rw [r2, w5]; simp only [Int.cast_le, Int.cast_lt, tch]
    rcases f2 v.1 with h1 | h1 <;> rw [h1] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    · have : ¬ (a.u.x.1 < px Q 1) := by omega
      exact ⟨fun h => absurd h.1.1.2 this, fun h => absurd h.1 (by decide)⟩
    · have : px Q 1 ≤ a.u.x.1 ∧ a.u.x.1 < px Q 2 := by omega
      exact ⟨fun h => ⟨trivial, h.1.2, h.2⟩, fun h => ⟨⟨this, h.2.1⟩, h.2.2⟩⟩
  | x2lo =>
    rw [hf'] at w5 hd; simp only [faceDepth, faceFoot] at w5 hd
    have hd : a.u.x.2 ≤ Q.x2 + 8 := by have : (a.u.x.2 : ℝ) ≤ Q.x2 + 8 := by linarith
                                       exact_mod_cast this
    rw [r3, w5]; simp only [Int.cast_le, Int.cast_lt, tch]
    rcases f2 v.2.1 with h1 | h1 <;> rw [h1] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    · have : py Q 0 ≤ a.u.x.2 ∧ a.u.x.2 < py Q 1 := by omega
      exact ⟨fun h => ⟨trivial, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, this⟩, h.2.2⟩⟩
    · have : ¬ (py Q 1 ≤ a.u.x.2) := by omega
      exact ⟨fun h => absurd h.1.2.1 this, fun h => absurd h.1 (by decide)⟩
  | x2hi =>
    rw [hf'] at w5 hd; simp only [faceDepth, faceFoot] at w5 hd
    have hd : Q.x2 + Q.L2 - 1 - 8 ≤ a.u.x.2 := by have : (Q.x2 : ℝ) + Q.L2 - 1 - 8 ≤ a.u.x.2 := by linarith
                                                  exact_mod_cast this
    rw [r4, w5]; simp only [Int.cast_le, Int.cast_lt, tch]
    rcases f2 v.2.1 with h1 | h1 <;> rw [h1] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    · have : ¬ (a.u.x.2 < py Q 1) := by omega
      exact ⟨fun h => absurd h.1.2.2 this, fun h => absurd h.1 (by decide)⟩
    · have : py Q 1 ≤ a.u.x.2 ∧ a.u.x.2 < py Q 2 := by omega
      exact ⟨fun h => ⟨trivial, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, this⟩, h.2.2⟩⟩
open Classical in
/-- the raw tiles of a child carry the actions of the corresponding tile of the box -/
theorem on_inh (h : Big Q) (hR : Rg Q lam) (v : V8) {T : Tile} (hT : tch v T.f) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    (inh Q lam v).filter (fun a => a.f = T.f ∧ a.foot ∈ T.region (ch Q v)) = onTile Q lam (emb v T) := by
  unfold inh onTile
  rw [List.filter_filter]
  refine List.filter_congr fun a ha => ?_
  rw [emb_f, emb_region h v h1 h2, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h => h.1, fun h' => ⟨h', (inB_iff h hR ha v).2 ⟨by rw [h'.1]; exact hT, ?_⟩⟩⟩
  rw [h'.1]
  exact tile_sub (ch_lat h v) T.f T.j T.k1 T.k2 h1 h2 h'.2
theorem inh_face (h : Big Q) (hR : Rg Q lam) (v : V8) {a} (ha : a ∈ inh Q lam v) : tch v a.f := by
  obtain ⟨h1, h2⟩ := mem_inh.1 ha; exact ((inB_iff h hR h1 v).1 h2).1
/-- sums over the actions of the box split over the children -/
theorem inh_sum {A : Type*} [AddCommMonoid A] (h : Big Q) (hR : Rg Q lam) (g : Action → A) : ∑ v, ((inh Q lam v).map g).sum = (lam.acts.map g).sum := by
  classical
  unfold inh
  simp only [sum_filter_list]
  rw [← sum_list_comm]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨w1, w2, w3, -⟩ := hR.wf a ha
  have D := (two h).D
  obtain ⟨v, -, h1⟩ := D.cov a.u.x w1 a.t w2 w3 (hR.tm a ha)
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun v' _ hne => if_neg fun h2 => hne (D.dis v' (Finset.mem_univ _) v (Finset.mem_univ _) a.u.x a.t h2.1 h2.2 h1.1 h1.2)]
  exact if_pos h1
theorem dem_zero (h : Big Q) (hR : Rg Q lam) (hn : netCount Q lam = 0) : ∑ v, dem Q lam v = 0 := by
  have e0 := layer_sum h 0 fun x => (lam.wlo x).n
  have e1 := layer_sum h 1 fun x => (lam.whi x).n
  unfold dem; rw [Finset.sum_add_distrib]
  have := inh_sum h hR fun a => a.u.dn
  unfold sumDn; rw [this]
  unfold netCount sumDn count at hn
  have s : ∑ v : V8, (if v.2.2 = 0 then count (ch Q v).sites lam.wlo else - count (ch Q v).sites lam.whi) = count Q.sites lam.wlo - count Q.sites lam.whi := by
    unfold count; rw [← e0, ← e1]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide)]; ring
  rw [s]; unfold count; linarith
theorem demp_zero (h : Big Q) (hR : Rg Q lam) (hn : netParity Q lam = 0) : ∑ v, demp Q lam v = 0 := by
  have e0 := layer_sum h 0 fun x => (lam.wlo x).par
  have e1 := layer_sum h 1 fun x => (lam.whi x).par
  unfold demp; rw [Finset.sum_add_distrib]
  rw [inh_sum h hR fun a => a.u.dpar]
  unfold netParity at hn
  have s : ∑ v : V8, (if v.2.2 = 0 then parity (ch Q v).sites lam.wlo else - parity (ch Q v).sites lam.whi) = parity Q.sites lam.wlo - parity Q.sites lam.whi := by
    unfold parity; rw [← e0, ← e1]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide)]; ring
  rw [s]
  have h2 : ∀ a b c : ZMod 2, a - b - c = 0 → b - a + c = 0 := by decide
  exact h2 _ _ _ hn
variable {D : PD} {Pal : Palette} {s : D.K → ℝ} {wm : Word} {L : List Ev} {P : Params}
/-- raw faces: the tiles of the box -/
theorem on_raw (h : Big Q) (hR : Rg Q lam) (hW : Wid Q D.J) (hT : Tim D Pal Q s) (hL : IsL D Q s L) (v : V8) {T : Tile} (hf : tch v T.f) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    onTile (ch Q v) (rc Q lam wm L v) T = onTile Q lam (emb v T) := by
  classical
  have e : onTile (ch Q v) (rc Q lam wm L v) T = (inh Q lam v ++ hv (ch Q v) L).filter fun a => a.f = T.f ∧ a.foot ∈ T.region (ch Q v) := by
    unfold onTile; rw [rc_acts]
  rw [e, List.filter_append, on_inh h hR v hf h1 h2, List.filter_eq_nil_iff.2 fun a ha => ?_, List.append_nil]
  obtain ⟨κ, i, rfl, rfl⟩ := new_face h hW hT hL ha
  simp only [decide_eq_true_eq]; rintro ⟨h3, -⟩
  have : tch (cv κ.1.1 i) (Fc κ.1.1.1 i) := by rw [← h3] at hf; exact hf
  exact Fc_not _ _ this
theorem on_int (h : Big Q) (hR : Rg Q lam) (hW : Wid Q D.J) (hT : Tim D Pal Q s) (hL : IsL D Q s L) (e : LE) (i : Fin 2) (k1 k2 : Fin (2 ^ D.J)) :
    ((onTile (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k1, k2⟩ : List Action) : Multiset Action) = ∑ r : Fin (D.lets (e, k1, k2)).length, {aK D Q s i ⟨(e, k1, k2), r⟩} := by
  classical
  rw [← on_new h hW hT hL e i k1 k2]
  have e' : onTile (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k1, k2⟩ = (inh Q lam (cv e i) ++ hv (ch Q (cv e i)) L).filter fun a => a.f = Fc e.1 i ∧ a.foot ∈ (⟨Fc e.1 i, D.J, k1, k2⟩ : Tile).region (ch Q (cv e i)) := by
    unfold onTile; rw [rc_acts]
  rw [e', List.filter_append, List.filter_eq_nil_iff.2 fun a ha => ?_, List.nil_append]
  simp only [decide_eq_true_eq]; rintro ⟨h3, -⟩
  have := inh_face h hR _ ha; rw [h3] at this
  exact Fc_not _ _ this
/-- the port is standard -/
theorem std_int (h : Big Q) (hR : Rg Q lam) (hW : Wid Q D.J) (hT : Tim D Pal Q s) (hL : IsL D Q s L) (e : LE) (i : Fin 2) (k1 k2 : Fin (2 ^ D.J)) :
    StdLateral Pal (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k1, k2⟩ := by
  have hon := on_int (wm := wm) h hR hW hT hL e i k1 k2
  refine ⟨⟨sg i * D.fn e (k1, k2), D.bt e (k1, k2), decide (i = 0), ?_⟩, fun a ha => ?_⟩
  · have : List.Perm ((onTile (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k1, k2⟩).map fun a => (a.u.a, a.u.a')) ((D.lets (e, k1, k2)).map (sw i)) := by
      refine Multiset.coe_eq_coe.1 ?_
      rw [← Multiset.map_coe, hon, map_sum']
      simp only [Multiset.map_singleton]
      have e2 : ∀ (l : List (Letter × Letter)), ∑ r : Fin l.length, ({sw i (l.get r)} : Multiset (Letter × Letter)) = ((l.map (sw i) : List _) : Multiset _) := fun l => by
        rw [sum_get l fun x => ({sw i x} : Multiset (Letter × Letter))]
        induction l with
        | nil => rfl
        | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; rfl
      exact e2 _
    refine this.trans ?_
    unfold PD.lets
    rcases f2 i with rfl | rfl
    · have : sw 0 = id := by funext x; simp [sw]
      rw [this, List.map_id]; simp [sg]
    · have : sw 1 = Prod.swap := by funext x; simp [sw]
      rw [this]; have := swap_port (D.fn e (k1, k2)) (D.bt e (k1, k2)) true; simpa [sg] using this
  · have : a ∈ ((onTile (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k1, k2⟩ : List Action) : Multiset Action) := ha
    rw [hon, Multiset.mem_sum] at this
    obtain ⟨r, -, h1⟩ := this
    rw [Multiset.mem_singleton.1 h1]
    refine ⟨slot D ⟨(e, k1, k2), r⟩, hT.num _, ?_⟩
    rw [ch_pt, cv_c]
    exact ⟨hT.s1 ⟨(e, k1, k2), r⟩, hT.s2 ⟨(e, k1, k2), r⟩⟩
/-- **flux of the internal faces on every level** -/
theorem flux_int (P : Params) (h : Big Q) (hR : Rg Q lam) (hW : Wid Q D.J) (hT : Tim D Pal Q s) (hL : IsL D Q s L) {N : LE → ℕ → ℕ × ℕ → ℤ} (hN : ∀ e, Addv (N e))
    (hfn : ∀ e k, D.fn e k = N e D.J k) (e : LE) (i : Fin 2) {j : ℕ} (hj : j ≤ D.J) {k1 k2 : ℕ} (h1 : k1 < 2 ^ j) (h2 : k2 < 2 ^ j) :
    flux P (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, j, k1, k2⟩ = sg i * N e j (k1, k2) := by
  have A1 : Addv fun j (k : ℕ × ℕ) => flux P (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, j, k.1, k.2⟩ := fun j k => flux_kids (ch_lat h _) P _ _ j k
  have A2 : Addv fun j (k : ℕ × ℕ) => (sg i * N e j k : ℝ) := fun j k => by
    simp only; rw [hN e j k, ← Finset.mul_sum]; push_cast; rfl
  refine addv_ext A1 A2 (J := D.J) (fun k h1 h2 => ?_) j hj (k1, k2) h1 h2
  try simp only
  rw [flux_lat _ _ _ (Fc_lat _ _)]
  have := on_int (wm := wm) h hR hW hT hL e i ⟨k.1, h1⟩ ⟨k.2, h2⟩
  have e2 : sumDn (onTile (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k.1, k.2⟩) = -(sg i * N e D.J k) := by
    have g := congrArg (fun M : Multiset Action => (M.map fun a => dnL (a.u.a, a.u.a')).sum) this
    simp only at g
    rw [sum_aK dnL i, (port_i i _).1, Multiset.map_coe, Multiset.sum_coe] at g
    unfold PD.lets at g
    rw [port_dn, hfn] at g
    unfold sumDn; rw [mul_neg] at g; exact g
  rw [e2]; push_cast; ring
/-- **the demand of a child is minus the centred flux through its three outer quarter faces** -/
theorem dem_flux (h : Big Q) (hR : Rg Q lam) (v : V8) : (dem Q lam v : ℝ) - (if v.2.2 = 0 then P.ν * (ch Q v).sites.card else -(P.ν * (ch Q v).sites.card)) =
    -(flux P Q lam (emb v ⟨fx v, 0, 0, 0⟩) + flux P Q lam (emb v ⟨fy v, 0, 0, 0⟩) + flux P Q lam (emb v ⟨ft v, 0, 0, 0⟩)) := by
  classical
  have one : (0 : ℕ) < 2 ^ 0 := by norm_num
  have tx : tch v (fx v) := by unfold fx; rcases f2 v.1 with h | h <;> rw [h] <;> simp [tch, h]
  have ty : tch v (fy v) := by unfold fy; rcases f2 v.2.1 with h | h <;> rw [h] <;> simp [tch, h]
  have lx : (fx v).temporal = false := by unfold fx; split_ifs <;> rfl
  have ly : (fy v).temporal = false := by unfold fy; split_ifs <;> rfl
  have lt : (ft v).temporal = true := by unfold ft; split_ifs <;> rfl
  have ne : fx v ≠ fy v := by unfold fx fy; split_ifs <;> simp
  have key : ∀ f, tch v f → sumDn (onTile Q lam (emb v ⟨f, 0, 0, 0⟩)) = ((inh Q lam v).map fun a => if a.f = f then a.u.dn else 0).sum := fun f hf => by
    rw [← on_inh h hR v (T := ⟨f, 0, 0, 0⟩) hf one one]
    unfold sumDn; rw [sum_filter_list]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨h1, h2⟩ := mem_inh.1 ha
    have h3 := ((inB_iff h hR h1 v).1 h2).2
    by_cases hc : a.f = f
    · rw [if_pos ⟨hc, hc ▸ h3⟩, if_pos hc]
    · rw [if_neg fun h => hc h.1, if_neg hc]
  have ne2 : fx v ≠ ft v := by unfold fx ft; split_ifs <;> simp
  have ne3 : fy v ≠ ft v := by unfold fy ft; split_ifs <;> simp
  have tt : tch v (ft v) := by unfold ft; rcases f2 v.2.2 with h | h <;> rw [h] <;> simp [tch, h]
  have sm : sumDn (inh Q lam v) = sumDn (onTile Q lam (emb v ⟨fx v, 0, 0, 0⟩)) + sumDn (onTile Q lam (emb v ⟨fy v, 0, 0, 0⟩)) + sumDn (onTile Q lam (emb v ⟨ft v, 0, 0, 0⟩)) := by
    rw [key _ tx, key _ ty, key _ tt, ← List.sum_map_add, ← List.sum_map_add]
    unfold sumDn; congr 1
    refine List.map_congr_left fun a ha => ?_
    have h1 := inh_face h hR v ha
    have : a.f = fx v ∨ a.f = fy v ∨ a.f = ft v := by
      revert h1; unfold fx fy ft tch
      cases a.f <;> intro h1 <;> simp at h1 <;> simp [h1]
    rcases this with h3 | h3 | h3 <;> rw [h3] <;> simp [ne, ne.symm, ne2, ne2.symm, ne3, ne3.symm]
  have ftem : flux P Q lam (emb v ⟨ft v, 0, 0, 0⟩) = (if v.2.2 = 0 then -((count (ch Q v).sites lam.wlo : ℝ) - P.ν * (ch Q v).sites.card) else (count (ch Q v).sites lam.whi : ℝ) - P.ν * (ch Q v).sites.card) - sumDn (onTile Q lam (emb v ⟨ft v, 0, 0, 0⟩)) := by
    have si := (emb_sites h v (T := ⟨ft v, 0, 0, 0⟩) lt one one).trans (root_sites h v _ lt)
    have ff := emb_f v ⟨ft v, 0, 0, 0⟩
    unfold flux
    rw [ff, si]; simp only [NP]; rw [si]
    rcases f2 v.2.2 with hc | hc <;> simp [ft, hc]
  rw [ftem, flux_lat _ _ _ (by rw [emb_f]; exact lx), flux_lat _ _ _ (by rw [emb_f]; exact ly)]
  unfold dem; rw [sm]
  rcases f2 v.2.2 with hc | hc
  · rw [if_pos hc, if_pos hc, if_pos hc]; push_cast; ring
  · have : ¬ v.2.2 = 0 := by rw [hc]; decide
    rw [if_neg this, if_neg this, if_neg this]; push_cast; ring
theorem data (h : Big Q) (hR : Rg Q lam) (hs : 0 < Q.s) (hn : netCount Q lam = 0) {Y : ℝ} (hY : ∀ v : V8, ∀ f, tch v f → |flux P Q lam (emb v ⟨f, 0, 0, 0⟩)| ≤ Y) (J : ℕ) :
    ∃ f N M u, Dat P Q lam J f N M u Y := by
  classical
  have hw : 0 < (Q.s / 2) ^ 2 := by positivity
  let a : E12 → ℝ := fun e => if e.1 = 2 then P.ν * (ch Q (e.2.1, e.2.2, 0)).sites.card else 0
  obtain ⟨f, f1, f2'⟩ := bal8 (dem Q lam) (dem_zero h hR hn) a
  have sc : ∀ v : V8, (ch Q (v.1, v.2.1, 0)).sites = (ch Q v).sites := fun v => by ext x; rw [mem_ch h, mem_ch h]
  have oa : ∀ v, out a v = if v.2.2 = 0 then P.ν * (ch Q v).sites.card else -(P.ν * (ch Q v).sites.card) := fun v => by
    unfold out; simp only [a]
    rw [if_neg (show ¬ (0 : Fin 3) = 2 by decide), if_neg (show ¬ (1 : Fin 3) = 2 by decide), sc v]; simp
  have res : ∀ v, |(dem Q lam v : ℝ) - out a v| ≤ 3 * Y := fun v => by
    rw [oa, dem_flux h hR v, abs_neg]
    have tx : tch v (fx v) := by unfold fx; rcases f2 v.1 with h | h <;> rw [h] <;> simp [tch, h]
    have ty : tch v (fy v) := by unfold fy; rcases f2 v.2.1 with h | h <;> rw [h] <;> simp [tch, h]
    have tt : tch v (ft v) := by unfold ft; rcases f2 v.2.2 with h | h <;> rw [h] <;> simp [tch, h]
    have := abs_add_three (flux P Q lam (emb v ⟨fx v, 0, 0, 0⟩)) (flux P Q lam (emb v ⟨fy v, 0, 0, 0⟩)) (flux P Q lam (emb v ⟨ft v, 0, 0, 0⟩))
    linarith [hY v _ tx, hY v _ ty, hY v _ tt]
  have res' : ∀ e, |(f e : ℝ) - a e| ≤ 1 + 24 * Y := fun e => by
    refine (f2' e).trans ?_
    have := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V8)) => res v
    rw [Finset.sum_const, Finset.card_univ] at this
    simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; linarith
  let u : E12 → ℝ := fun e => ((f e : ℝ) - a e) / (Q.s / 2) ^ 2
  let rf : ℕ → ℕ × ℕ → ℝ := fun j _ => (Q.s / 2 / 2 ^ j) ^ 2
  have hrf : ∀ j k, rf j k = ∑ c, rf (j + 1) (kid k c) := fun j k => by
    simp only [rf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rw [pow_succ (2 : ℝ) j]; have : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp; try norm_num
    try ring
  have le4 : ∀ {N : ℕ → ℕ × ℕ → ℤ} {x : ℝ} {g : ℕ → ℕ × ℕ → ℝ}, (∀ j k, 1 ≤ j → k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - g j k| ≤ 2) → |(N 0 (0, 0) : ℝ) - g 0 (0, 0)| ≤ 4 →
      ∀ j (k : ℕ × ℕ), k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - g j k| ≤ 4 := fun h h0 j k h1 h2 => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain ⟨a, b⟩ := k; simp only [pow_zero, Nat.lt_one_iff] at h1 h2; subst h1; subst h2; exact h0
    · exact (h j k hj h1 h2).trans (by norm_num)
  have uu : ∀ e, u e * (Q.s / 2) ^ 2 = f e - a e := fun e => div_mul_cancel₀ _ hw.ne'
  have exN : ∀ e : LE, ∃ N : ℕ → ℕ × ℕ → ℤ, N 0 (0, 0) = f (lE e) ∧ Addv N ∧ ∀ j k, k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - u (lE e) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4 := fun e => by
    have ae : a (lE e) = 0 := by
      simp only [a]; rw [if_neg]; unfold lE dE; simp only; split_ifs <;> decide
    have h0 : |((f (lE e) : ℤ) : ℝ) - 0 * (0 : ℝ) - u (lE e) * rf 0 (0, 0)| ≤ 4 := by
      simp only [rf, pow_zero, div_one]; rw [uu, ae]; simp
    obtain ⟨N, n1, n2, n3⟩ := FH.Fin.D_6_3 0 (u (lE e)) (fun _ _ => 0) rf (fun _ _ => by simp) hrf (f (lE e)) h0
    refine ⟨N, n1, n2, le4 (x := 0) (fun j k a b c => by have := n3 j k a b c; simp only [zero_mul, sub_zero] at this; exact this) ?_⟩
    rw [n1]; simpa [rf] using h0
  have exM : ∀ e : Fin 2 × Fin 2, ∃ N : ℕ → ℕ × ℕ → ℤ, N 0 (0, 0) = f (2, e) ∧ Addv N ∧ ∀ j k, k.1 < 2 ^ j → k.2 < 2 ^ j → |(N j k : ℝ) - P.ν * (mR Q j (e, k)).card - u (2, e) * (Q.s / 2 / 2 ^ j) ^ 2| ≤ 4 := fun e => by
    let act : ℕ → ℕ × ℕ → ℝ := fun j k => (mR Q j (e, k)).card
    have hact : ∀ j k, act j k = ∑ c, act (j + 1) (kid k c) := fun j k => by
      have := siteSum_kids (ch_lat h (e.1, e.2, 0)) (fun _ => 1) .tlo j k
      simpa [siteSum, act, mR] using this
    have h0 : |((f (2, e) : ℤ) : ℝ) - P.ν * act 0 (0, 0) - u (2, e) * rf 0 (0, 0)| ≤ 4 := by
      have : act 0 (0, 0) = (ch Q (e.1, e.2, 0)).sites.card := by simp only [act, mR]; rw [root_sites h _ _ rfl]
      simp only [rf, pow_zero, div_one]; rw [uu, this]; simp [a]
    obtain ⟨N, n1, n2, n3⟩ := FH.Fin.D_6_3 P.ν (u (2, e)) act rf hact hrf (f (2, e)) h0
    refine ⟨N, n1, n2, fun j k a b => ?_⟩
    have := le4 (x := 0) (N := N) (g := fun j k => P.ν * act j k + u (2, e) * rf j k) (fun j k a b c => by have := n3 j k a b c; rwa [sub_sub] at this) (by rw [n1, ← sub_sub]; exact h0) j k a b
    rwa [← sub_sub] at this
  choose N n1 n2 n3 using exN
  choose M m1 m2 m3 using exM
  refine ⟨f, N, M, u, f1, n2, m2, n1, m1, n3, m3, fun e => ?_⟩
  simp only [u]; rw [abs_div, abs_of_pos hw]
  exact div_le_div_of_nonneg_right (res' e) hw.le
end FH.QG.SH
