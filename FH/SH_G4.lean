/-
FH.SH_G4: **the invariant of the dyadic boxes for a prescribed field** (Theorem D.17, *Grid*). `NdV`: as `Nd` (FH.SH_Node), but the standard faces of a box `κ` of level `i` have the density `a · me g + u` with a constant correction `|u| ≤ An`, and the fluxes of ALL faces
of a level at most `e`, raw ones included, are within `Y` of `a · me g` times the area. `nd_childV`: the children satisfy it again. No axioms, no `sorry`.
-/
import FH.SH_G3
import FH.SH_Kid
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
/-- the face `f` of the box `κ` of level `i` lies on the boundary of the root -/
def Bdf (i : ℕ) (κ : K3) : Face → Prop
  | .x1lo => κ.1 = 0 | .x1hi => κ.1 + 1 = 2 ^ i | .x2lo => κ.2.1 = 0 | .x2hi => κ.2.1 + 1 = 2 ^ i | .tlo => κ.2.2 = 0 | .thi => κ.2.2 + 1 = 2 ^ i
theorem Bdf.ck {i : ℕ} {κ : K3} {f : Face} (h : Bdf i κ f) {v : V8} (hf : tch v f) : Bdf (i + 1) (SH.ck κ v) f := by
  cases f <;> simp only [Bdf, tch, SH.ck] at h hf ⊢ <;> rw [hf] <;> simp only [Fin.val_zero, Fin.val_one] <;> (try rw [pow_succ]) <;> omega
theorem nc_ch (hd : D1 P c) (h : Big Q) (hN : Near c Q) (v : V8) : (ch Q v).IsNearCube (c.k₀ / 2 + 4 * c.cP) := by
  obtain ⟨⟨l1, l2, l3, l4⟩, h1, h2, h3⟩ := hN
  have hcP : (256 : ℝ) ≤ c.cP := by have := hd.cPb; norm_num [b₀] at this; exact this
  have kk : Kn c Q.s / 2 + 128 ≤ c.k₀ / 2 + 4 * c.cP := by have := min_le_left c.k₀ (Q.s / 16 + 2 * c.cP); unfold Kn; linarith
  have e1 : (((ch Q v).L1 : ℕ) : ℝ) = ((px Q (v.1 + 1) - px Q v.1 : ℤ) : ℝ) := by
    have : (((ch Q v).L1 : ℕ) : ℤ) = px Q (v.1 + 1) - px Q v.1 := by have := ch_X1 h v; rw [ch_x1] at this; omega
    exact_mod_cast this
  have e2 : (((ch Q v).L2 : ℕ) : ℝ) = ((py Q (v.2.1 + 1) - py Q v.2.1 : ℤ) : ℝ) := by
    have : (((ch Q v).L2 : ℕ) : ℤ) = py Q (v.2.1 + 1) - py Q v.2.1 := by have := ch_X2 h v; rw [ch_x2] at this; omega
    exact_mod_cast this
  have s1 := side_half Q.ph.o.1 Q.ph.up1 Q.x1 Q.L1 l1 l3 v.1 v.1.2
  have s2 := side_half Q.ph.o.2 Q.ph.up2 Q.x2 Q.L2 l2 l4 v.2.1 v.2.1.2
  rw [abs_le] at h1 h2 h3 s1 s2
  refine ⟨ch_lat h v, ?_, ?_, ?_⟩
  · rw [ch_s, e1, abs_le]; unfold px; constructor <;> linarith [s1.1, s1.2, h1.1, h1.2]
  · rw [ch_s, e2, abs_le]; unfold py; constructor <;> linarith [s2.1, s2.2, h2.1, h2.2]
  · rw [ch_s, ch_len, abs_le]; constructor <;> linarith [h3.1, h3.2]
/-- the invariant -/
structure NdV (Pal : Palette) (P : Params) (c : DConst) (Q₀ : Box) (l₀ : Record) (G : Finset ℝ) (δ a : ℝ) (g : K3 → Face → ℝ) (Y An M : ℝ) (e i : ℕ) (κ : K3) (W : Box) (r : Record) (I : Finset Face) (u : Face → ℝ) (em : Tile → Tile) : Prop where
  near : Near c W
  s : W.s = Q₀.s / 2 ^ i
  wf : WellFormed W r
  foot : ∀ a ∈ r.acts, a.foot = faceFoot a.f a.u.x a.t
  dep : ∀ a ∈ r.acts, faceDepth W a.f a.u.x a.t ≤ 8
  net : netCount W r = 0
  par : netParity W r = 0
  opp : ¬ (.x1lo ∈ I ∧ .x1hi ∈ I) ∧ ¬ (.x2lo ∈ I ∧ .x2hi ∈ I) ∧ ¬ (.tlo ∈ I ∧ .thi ∈ I) ∨ i = 0
  reg : ∀ f ∉ I, RegV Pal P W r f (fun j k => a * me g (e - i) κ f j k + u f)
  anch : ∀ f ∉ I, |u f| ≤ An
  raw : RawEmb P.B Q₀ l₀ W r I em
  emj : ∀ T, (em T).j = T.j + i
  inj : ∀ T ∈ allTiles P.B W, ∀ T' ∈ allTiles P.B W, T.f ∈ I → T'.f ∈ I → em T = em T' → T = T'
  sub : (r.acts.filter fun a => decide (a.f ∈ I)).Sublist l₀.acts
  half : ∀ a ∈ r.acts, a.f ∉ I → a.kind = .half
  planes : ∀ k ≤ 2 ^ lastLevel P.B W.s, ∃ k' ≤ 2 ^ lastLevel P.B Q₀.s, tplane W (lastLevel P.B W.s) k = tplane Q₀ (lastLevel P.B Q₀.s) k'
  pne : ∀ a ∈ r.acts, ∀ k ≤ 2 ^ lastLevel P.B W.s, a.t ≠ tplane W (lastLevel P.B W.s) k
  sepG : ∀ a ∈ r.acts, a.f ∉ I → (∀ g ∈ G, δ ≤ |a.t - g|) ∧ ∀ k ≤ 2 ^ lastLevel P.B W.s, δ ≤ |a.t - tplane W (lastLevel P.B W.s) k|
  pair : r.acts.Pairwise fun a b => a.f ∉ I → b.f ∉ I → δ ≤ |a.t - b.t|
  site : FH.X.SiteGap Pal r I
  slot : ∀ a ∈ r.acts, a.f ∉ I → SlP Pal (lastLevel P.B Q₀.s) Q₀ a
  fl : ∀ T ∈ allTiles P.B W, T.j + i ≤ e → |flux P W r T - a * me g (e - i) κ T.f T.j (T.k1, T.k2) * T.width W ^ 2| ≤ Y
  nac : (r.acts.length : ℝ) ≤ M
  depE : ∀ a ∈ r.acts, a.f ∈ I → faceDepth W a.f a.u.x a.t = faceDepth Q₀ a.f a.u.x a.t
  idx : In i κ
  ibd : ∀ f ∈ I, Bdf i κ f
  nc : 1 ≤ i → W.IsNearCube (c.k₀ / 2 + 4 * c.cP)
variable {Pal : Palette} {P : Params} {c : DConst} {Q₀ : Box} {l₀ : Record} {G : Finset ℝ} {δ a Y An M' : ℝ} {gg : K3 → Face → ℝ} {e i : ℕ} {κ₀ : K3} {W : Box} {r : Record} {I : Finset Face} {u : Face → ℝ} {em : Tile → Tile}
  {J : ℕ} {f : E12 → ℤ} {N : LE → ℕ → ℕ × ℕ → ℤ} {M : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} {w : E12 → ℝ} {b : E12 → ZMod 2} {s : (mkD J N b).K → ℝ}
/-- the densities of the internal faces of the box `κ` -/
def tI (a : ℝ) (g : K3 → Face → ℝ) (m : ℕ) (κ : K3) (e : E12) (j : ℕ) (k : ℕ × ℕ) : ℝ := a * me g m (ck κ (es 0 e)) (hiF e.1) j k
theorem uF_lin (a : ℝ) (x y : E12 → ℝ) (v : V8) (f : Face) : uF (fun e => a * x e + y e) v f = a * uF x v f + uF y v f := by cases f <;> simp only [uF] <;> ring
theorem uF_tI {m : ℕ} (h : NbF gg e) (hi : i + 1 + m = e) {κ : K3} (hκ : In i κ) (v : V8) {f : Face} (hf : ¬ tch v f) (j : ℕ) (q : ℕ × ℕ) (w : E12 → ℝ) :
    uF (fun x => tI a gg m κ x j q + w x) v f = a * me gg m (ck κ v) f j q + uF w v f := by
  unfold tI; rw [uF_lin, uF_me h hi hκ v hf]
/-- a face of the box is standard for the child -/
theorem reg_chV (h : Big W) {v : V8} {q : Record} {g : Face} {y y' : ℕ → ℕ × ℕ → ℝ} (hy : ∀ T ∈ allTiles P.B (ch W v), T.f = g → y (emb v T).j ((emb v T).k1, (emb v T).k2) = y' T.j (T.k1, T.k2)) (hB : 0 < P.B) (hs : 2 * (P.B : ℝ) ≤ W.s) (hg : g ∈ IF v) (hr : RegV Pal P W r g y) (hE : RawEmb P.B W r (ch W v) q (IF v) (emb v)) : RegV Pal P (ch W v) q g y' := by
  have mem : ∀ {T : Tile}, T ∈ tilesAt (lastLevel P.B (ch W v).s) → T ∈ allTiles P.B (ch W v) := fun {T} hT => Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (Nat.lt_succ_self _), hT⟩
  have up : ∀ {T : Tile}, T ∈ tilesAt (lastLevel P.B (ch W v).s) → emb v T ∈ tilesAt (lastLevel P.B W.s) := fun {T} hT => by
    obtain ⟨h1, h2, h3⟩ := mem_tilesAt_D.1 hT
    rw [ch_s] at h1 h2 h3
    have := emb_lt v (T := T) (by rw [h1]; exact h2) (by rw [h1]; exact h3)
    rw [last_half hB hs]
    refine mem_tilesAt_D.2 ⟨by rw [emb_j, h1], ?_, ?_⟩ <;> rw [← h1]; exacts [this.1, this.2]
  refine ⟨fun hl T hT hTf => ?_, fun hl T hT hTf => ?_, fun T hT hTf => ?_⟩
  · obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := hE T (mem hT) (hTf ▸ hg)
    obtain ⟨g1, g2⟩ := hr.lat hl _ (up hT) (h1.trans hTf)
    rw [h4] at g1 g2
    refine ⟨g1, fun a ha => ?_⟩
    obtain ⟨κ, k1, k2⟩ := g2 a ha
    refine ⟨κ, k1, ?_⟩
    have : tplane W (emb v T).j (emb v T).k2 = tplane (ch W v) T.j T.k2 := by
      rw [ch_pt, emb_j]; congr 1
      obtain ⟨tf, tj, a1, a2⟩ := T; simp only at hTf; subst hTf
      cases tf <;> first | rfl | (simp [Face.temporal] at hl)
    rwa [this] at k2
  · obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := hE T (mem hT) (hTf ▸ hg)
    obtain ⟨π, g1⟩ := hr.tem hl _ (up hT) (h1.trans hTf)
    have h5 := h5 (hTf ▸ hl)
    refine ⟨π, fun x hx => ?_⟩
    have hN : ∀ w w' : Word, (∀ x ∈ T.sites (ch W v), w x = w' x) → NP W w (emb v T) = NP (ch W v) w' T := fun w w' hw => by
      unfold NP count; rw [h5]; exact Finset.sum_congr rfl fun x hx => by rw [hw x hx]
    have g1 := g1 x (h5 ▸ hx)
    rw [h5] at g1
    by_cases hlo : g = .tlo
    · rw [if_pos hlo] at g1 ⊢
      rw [hN r.wlo q.wlo fun x hx => (h6 x hx).1 (hTf.trans hlo), (h6 x hx).1 (hTf.trans hlo)] at g1; exact g1
    · have hhi : g = .thi := by cases g <;> simp [Face.temporal] at hl hlo ⊢
      rw [if_neg hlo] at g1 ⊢
      rw [hN r.whi q.whi fun x hx => (h6 x hx).2 (hTf.trans hhi), (h6 x hx).2 (hTf.trans hhi)] at g1; exact g1
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hE T hT (hTf ▸ hg)
    have := hr.r1 _ h0 (h1.trans hTf)
    rwa [(flux_of_raw h1 h4 h5 h6).1, h3, hy T hT hTf] at this
set_option maxHeartbeats 1000000 in
theorem nd_childV (hd : D1 P c) (hk : KOk P c c.k₀) (hg : NbF gg e) (n : NdV Pal P c Q₀ l₀ G δ a gg Y An M' e i κ₀ W r I u em) {m : ℕ} (eq : Fin m ≃ (mkD J N b).K) (S : StV Pal P W r J f N M (tI a gg (e - (i + 1)) κ₀) w Y b s (lK W s eq)) (hi : i + 1 ≤ e)
    (hAn : (1 + 24 * Y) / (W.s / 2) ^ 2 ≤ An) (hY : 0 ≤ Y) (hfit0 : Pal.lo Pal.N ≤ Q₀.len / 2 ^ lastLevel P.B Q₀.s) (hδ0 : 0 < δ) (hδ : δ ≤ Pal.gap)
    (h1 : ∀ κ, ∀ g ∈ G, δ ≤ |s κ - g|) (h2 : ∀ κ, ∀ a ∈ r.acts, δ ≤ |s κ - a.t|) (h3 : ∀ κ κ', κ ≠ κ' → δ ≤ |s κ - s κ'|) (v : V8) :
    NdV Pal P c Q₀ l₀ G δ a gg (100 * Y + 8) An (M' + m) e (i + 1) (ck κ₀ v) (ch W v) (rq Pal W r J M b (lK W s eq) v) (IF v ∩ I) (fun g => if g ∈ IF v then u g else uF w v g) (fun T => em (emb v T)) := by
  classical
  have hB := S.hB; have hs := S.s2; have hb := S.big
  have lh : lastLevel P.B W.s = J + 1 := by rw [last_half hB hs, S.hJ]
  have lc : lastLevel P.B (ch W v).s = J := by rw [ch_s]; exact S.hJ.symm
  have s0 : 0 < W.s := by have : (0:ℝ) < P.B := by exact_mod_cast hB
                          linarith
  have hE := S.raw v
  have wa : ∀ e, |w e| ≤ (1 + 24 * Y) / (W.s / 2) ^ 2 := S.dat.u
  have me1 : e - i = e - (i + 1) + 1 := by omega
  have emj : ∀ T ∈ allTiles P.B (ch W v), T.f ∈ IF v → me gg (e - i) κ₀ T.f (emb v T).j ((emb v T).k1, (emb v T).k2) = me gg (e - (i + 1)) (ck κ₀ v) T.f T.j (T.k1, T.k2) := fun T hT hf => by
    obtain ⟨-, t1⟩ := mem_allTiles hT; obtain ⟨-, t2, t3⟩ := mem_tilesAt_D.1 t1
    rw [me1]; exact me_emb _ κ₀ (mem_IF.1 hf) t2 t3
  have regn : ∀ g ∉ IF v ∩ I, RegV Pal P (ch W v) (rq Pal W r J M b (lK W s eq) v) g (fun j k => a * me gg (e - (i + 1)) (ck κ₀ v) g j k + if g ∈ IF v then u g else uF w v g) := fun g hg' => by
    by_cases h : g ∈ IF v
    · simp only [if_pos h]
      exact reg_chV hb (fun T hT hTf => by subst hTf; rw [emj T hT h]) hB hs h (n.reg g fun hI => hg' (Finset.mem_inter.2 ⟨h, hI⟩)) hE
    · simp only [if_neg h]
      have := S.reg v h
      simp only [uF_tI hg (show i + 1 + (e - (i + 1)) = e by omega) n.idx v (fun h' => h (mem_IF.2 h'))] at this
      exact this
  have old : ∀ {a}, a ∈ inh W r v → a ∈ r.acts ∧ a.f ∈ IF v := fun {a} ha => ⟨(mem_inh.1 ha).1, mem_IF.2 (inh_face hb S.rok v ha)⟩
  have nw : ∀ {a}, a ∈ hv (ch W v) (lK W s eq) → ∃ κ : (mkD J N b).K, ∃ j : Fin 2, v = cv κ.1.1 j ∧ a = aK _ W s j κ := fun {a} ha => new_face hb S.wid S.tim S.isL ha
  have nwF : ∀ {a}, a ∈ hv (ch W v) (lK W s eq) → a.f ∉ IF v := fun {a} ha hf => by
    obtain ⟨κ, j, h4, rfl⟩ := nw ha; rw [h4] at hf; exact Fc_not _ _ (mem_IF.1 hf)
  have cpl : ∀ k ≤ 2 ^ J, ∃ k' ≤ 2 ^ (J + 1), tplane (ch W v) J k = tplane W (J + 1) k' := fun k hk => ⟨_, by
      have := Nat.mul_le_mul_left (2 ^ J) (fin2_le v.2.2); rw [pow_succ]; omega, ch_pt v J k⟩
  have oI : ∀ {a}, a ∈ inh W r v → a.f ∉ IF v ∩ I → a.f ∉ I := fun {a} ha h hI => h (Finset.mem_inter.2 ⟨(old ha).2, hI⟩)
  have act : (rq Pal W r J M b (lK W s eq) v).acts = inh W r v ++ hv (ch W v) (lK W s eq) := rc_acts v
  refine ⟨near_ch hd hk hb n.near v, ?_, S.wf v, S.foot v, S.dep v, S.net v, S.even v, .inl ?_, regn, fun g hg => ?_, fun T hT hf => ?_, fun T => ?_, fun T hT T' hT' hf hf' he => ?_, ?_, fun a ha hf => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, n.idx.ck v, fun f hf => (n.ibd f (Finset.mem_inter.1 hf).2).ck (mem_IF.1 (Finset.mem_inter.1 hf).1), fun _ => nc_ch hd hb n.near v⟩
  · rw [ch_s, n.s, pow_succ]; field_simp
  · simp only [Finset.mem_inter, mem_IF, tch]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd (h.1.1.symm.trans h.2.1) (by decide)
  · by_cases h : g ∈ IF v
    · rw [if_pos h]; exact n.anch g fun hI => hg (Finset.mem_inter.2 ⟨h, hI⟩)
    · rw [if_neg h]; exact uF_abs (fun e => (wa e).trans hAn) _ _
  · obtain ⟨g1, g2⟩ := Finset.mem_inter.1 hf
    obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hE T hT g1
    obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := n.raw _ a0 (a1 ▸ g2)
    refine ⟨b0, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, fun ht => (b5 (a1 ▸ ht)).trans (a5 ht), fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact ((b6 x (by rw [a5 (by rw [h]; rfl)]; exact hx)).1 (a1.trans h)).trans ((a6 x hx).1 h)
    · exact ((b6 x (by rw [a5 (by rw [h]; rfl)]; exact hx)).2 (a1.trans h)).trans ((a6 x hx).2 h)
  · rw [n.emj, emb_j]; ring
  · obtain ⟨g1, g2⟩ := Finset.mem_inter.1 hf; obtain ⟨g1', g2'⟩ := Finset.mem_inter.1 hf'
    have := n.inj _ (emb_mem hB hs v hT) _ (emb_mem hB hs v hT') (by rwa [emb_f]) (by rwa [emb_f]) he
    obtain ⟨-, t1⟩ := mem_allTiles hT; obtain ⟨-, t2⟩ := mem_allTiles hT'
    exact (emb_inj hb (mem_tilesAt_D.1 t1).2 (mem_tilesAt_D.1 t2).2 (mem_IF.1 g1) (mem_IF.1 g1') this).2
  · rw [act, List.filter_append, (List.filter_eq_nil_iff.2 fun a ha => ?_ : (hv (ch W v) (lK W s eq)).filter (fun a => decide (a.f ∈ IF v ∩ I)) = []), List.append_nil]
    · refine List.Sublist.trans ?_ n.sub
      have : (inh W r v).filter (fun a => decide (a.f ∈ IF v ∩ I)) = (inh W r v).filter (fun a => decide (a.f ∈ I)) := List.filter_congr fun a ha => by
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Finset.mem_inter]; exact ⟨fun h => h.2, fun h => ⟨(old ha).2, h⟩⟩
      rw [this]
      exact List.Sublist.filter _ List.filter_sublist
    · simp only [decide_eq_true_eq, Finset.mem_inter]; exact fun h => nwF ha h.1
  · rw [act] at ha
    rcases List.mem_append.1 ha with h | h
    · exact n.half a (old h).1 (oI h hf)
    · obtain ⟨κ, j, -, rfl⟩ := nw h; rfl
  · intro k hk; rw [lc] at hk ⊢
    obtain ⟨k', a1, a2⟩ := cpl k hk
    rw [a2, ← lh]; exact n.planes k' (by rw [lh]; exact a1)
  · intro a ha k hk; rw [lc] at hk ⊢
    obtain ⟨k', a1, a2⟩ := cpl k hk
    rw [a2]
    rw [act] at ha
    rcases List.mem_append.1 ha with h | h
    · rw [← lh]; exact n.pne a (old h).1 k' (by rw [lh]; exact a1)
    · obtain ⟨κ, j, -, rfl⟩ := nw h
      intro hh
      have := gap_plane S.tim κ k'
      rw [show s κ = _ from hh, show (mkD J N b).J = J from rfl, sub_self, abs_zero] at this
      linarith [Pal.hgap]
  · intro a ha hf
    rw [act] at ha; rw [lc]
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨a1, a2⟩ := n.sepG a (old h).1 (oI h hf)
      refine ⟨a1, fun k hk => ?_⟩
      obtain ⟨k', b1, b2⟩ := cpl k hk
      rw [b2, ← lh]; exact a2 k' (by rw [lh]; exact b1)
    · obtain ⟨κ, j, -, rfl⟩ := nw h
      refine ⟨h1 κ, fun k hk => ?_⟩
      obtain ⟨k', b1, b2⟩ := cpl k hk
      rw [b2]; exact hδ.trans (gap_plane S.tim κ k')
  · rw [act, List.pairwise_append]
    refine ⟨((n.pair.sublist (List.filter_sublist (p := fun a => decide (inB (ch W v) a)))).imp_of_mem fun {a a'} ha ha' h g1 g2 => ?_), new_pair hb S.wid S.tim eq v fun κ κ' hne _ _ _ _ _ _ => h3 κ κ' hne, fun a ha a' ha' _ _ => ?_⟩
    · exact h (oI ha g1) (oI ha' g2)
    · obtain ⟨κ, j, -, rfl⟩ := nw ha'
      rw [abs_sub_comm]; exact h2 κ a (old ha).1
  · unfold FH.X.SiteGap
    rw [act, List.pairwise_append]
    refine ⟨((n.site.sublist (List.filter_sublist (p := fun a => decide (inB (ch W v) a)))).imp_of_mem fun {a a'} ha ha' h g1 g2 => ?_), new_pair hb S.wid S.tim eq v fun κ κ' hne j j' h1 h2 _ _ hs => gap_site hb S.wid S.tim hne (h1.symm.trans h2) hs, fun a ha a' ha' g1 _ hs => ?_⟩
    · exact h (oI ha g1) (oI ha' g2)
    · have ha0 := (old ha).1
      have hI := oI ha g1
      obtain ⟨κ, j, hv', rfl⟩ := nw ha'
      have sa := n.slot a ha0 hI
      have hkind := n.half a ha0 hI
      obtain ⟨w1, w2, w3, w4, w5⟩ := n.wf a ha0
      have w4 := (w4 hkind).1; have w5 := w5 (by rw [hkind]; simp)
      by_cases hax : ax a.f = κ.1.1.1
      · -- same axis: the sites are far apart
        exfalso
        have a0 := hb.x 0 (by norm_num); have a1 := hb.x 1 (by norm_num); have b0 := hb.y 0 (by norm_num); have b1 := hb.y 1 (by norm_num)
        simp only [zero_add, one_add_one_eq_two] at a0 a1 b0 b1
        have q1 := px0 W; have q2 := px2 W; have q3 := py0 W; have q4 := py2 W
        have hs' : a.u.x = site W J (lo2 _ κ.1) j := hs
        have j2 := j.2
        have hsx : κ.1.1.1 = 0 → a.u.x.1 = px W 1 - 1 + j := fun h0 => by rw [hs']; unfold site; rw [if_pos (show (lo2 _ κ.1).1.1 = 0 from h0)]
        have hsy : κ.1.1.1 = 1 → a.u.x.2 = py W 1 - 1 + j := fun h0 => by rw [hs']; unfold site; rw [if_neg (show ¬ (lo2 _ κ.1).1.1 = 0 by rw [show (lo2 _ κ.1).1.1 = _ from h0]; decide)]
        rcases f2 κ.1.1.1 with h0 | h0
        · have hsx := hsx h0
          rw [h0] at hax
          cases hf : a.f <;> rw [hf] at hax w5 <;> simp [ax] at hax
          · have := w5.2 hkind; omega
          · have := w5.2 hkind; omega
        · have hsy := hsy h0
          rw [h0] at hax
          cases hf : a.f <;> rw [hf] at hax w5 <;> simp [ax] at hax
          · have := w5.2 hkind; omega
          · have := w5.2 hkind; omega
      · refine slP_gap hfit0 sa ?_ (by rw [show (aK (mkD J N b) W s j κ).f = Fc κ.1.1.1 j from rfl, ax_Fc]; exact hax)
        have hk' : 2 ^ J * (κ.1.1.2.2 : ℕ) + κ.1.2.2 ≤ 2 ^ lastLevel P.B W.s := by rw [lh]; exact (ix_lt κ.1.1.2.2 κ.1.2.2.2).le
        obtain ⟨k', -, b2⟩ := n.planes _ hk'
        refine ⟨k', slot _ κ, S.tim.num κ, ?_, ?_, ?_⟩
        · show (2 * (κ.2 : ℕ) + (κ.1.1.1 : ℕ)) % 2 = ax (Fc κ.1.1.1 j); rw [ax_Fc]; have := κ.1.1.1.2; omega
        · rw [← b2, lh]; exact S.tim.s1 κ
        · rw [← b2, lh]; exact S.tim.s2 κ
  · intro a ha hf
    rw [act] at ha
    rcases List.mem_append.1 ha with h | h
    · exact n.slot a (old h).1 (oI h hf)
    · obtain ⟨κ, j, hv', rfl⟩ := nw h
      have hk' : 2 ^ J * (κ.1.1.2.2 : ℕ) + κ.1.2.2 ≤ 2 ^ lastLevel P.B W.s := by rw [lh]; exact (ix_lt κ.1.1.2.2 κ.1.2.2.2).le
      obtain ⟨k', -, b2⟩ := n.planes _ hk'
      refine ⟨k', slot _ κ, S.tim.num κ, ?_, ?_, ?_⟩
      · show (2 * (κ.2 : ℕ) + (κ.1.1.1 : ℕ)) % 2 = ax (Fc κ.1.1.1 j); rw [ax_Fc]; have := κ.1.1.1.2; omega
      · rw [← b2, lh]; exact S.tim.s1 κ
      · rw [← b2, lh]; exact S.tim.s2 κ
  · intro T hT hTe
    by_cases hf : T.f ∈ IF v
    · obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hE T hT hf
      rw [← (flux_of_raw (P := P) a1 a4 a5 a6).1, ← a3, ← emj T hT hf]
      have := n.fl _ a0 (by rw [emb_j]; omega)
      rw [a1] at this
      exact this.trans (by linarith)
    · have r1 := (regn T.f fun h => hf (Finset.mem_inter.1 h).1).r1 T hT rfl
      simp only [if_neg hf] at r1
      have hwT : T.width (ch W v) ≤ W.s / 2 := by unfold Tile.width; rw [ch_s]; exact div_le_self (by linarith) (one_le_pow₀ (by norm_num))
      have hw0 : 0 ≤ T.width (ch W v) := by unfold Tile.width; rw [ch_s]; positivity
      have a1 : |uF w v T.f * T.width (ch W v) ^ 2| ≤ 1 + 24 * Y := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (T.width (ch W v)))]
        have := uF_abs wa v T.f
        calc _ ≤ (1 + 24 * Y) / (W.s / 2) ^ 2 * (W.s / 2) ^ 2 := by gcongr
          _ = _ := by field_simp
      rw [abs_le] at r1 a1 ⊢
      constructor <;> linarith [r1.1, r1.2, a1.1, a1.2]
  · rw [act, List.length_append]
    have a1 : (inh W r v).length ≤ r.acts.length := List.length_filter_le _ _
    have a2 := hv_len (ch W v) (lK W s eq)
    have a3 : (lK W s eq).length = m := by unfold lK lst; simp
    have : ((inh W r v).length + (hv (ch W v) (lK W s eq)).length : ℕ) ≤ r.acts.length + m := by omega
    have : (((inh W r v).length + (hv (ch W v) (lK W s eq)).length : ℕ) : ℝ) ≤ (r.acts.length + m : ℕ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith [n.nac]
  · intro a ha hf
    obtain ⟨g1, g2⟩ := Finset.mem_inter.1 hf
    rw [act] at ha
    rcases List.mem_append.1 ha with h | h
    · rw [depth_ch hb (mem_IF.1 g1)]; exact n.depE a (old h).1 g2
    · exact absurd g1 (nwF h)
end FH.QG.SH
