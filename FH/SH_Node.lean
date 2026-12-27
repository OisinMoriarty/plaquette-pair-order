/-
FH.SH_Node: the invariant `Nd` of the dyadic boxes of the coarse grid of Lemma D.20 (l. 3509 of v27): a box `W` of level `i` of the root `(Q₀, l₀)` with raw faces `I` (tiles of the root) and standard faces with anchors `u`; `nd_child` (FH.SH_Kid):
one step gives eight children with the same invariant. `G` is a list of times that every new crossing avoids (the clock list and the pins of the root). No axioms, no `sorry`.
-/
import FH.SH_Child
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
/-- axis of a lateral face -/
def ax : Face → ℕ | .x1lo => 0 | .x1hi => 0 | .x2lo => 1 | .x2hi => 1 | _ => 2
/-- the time lies in a palette slot whose parity is the axis of the face (planes of the root) -/
def SlP (Pal : Palette) (L : ℕ) (Q₀ : Box) (a : Action) : Prop := ∃ k κ, κ < Pal.N ∧ κ % 2 = ax a.f ∧ tplane Q₀ L k + Pal.lo κ ≤ a.t ∧ a.t ≤ tplane Q₀ L k + Pal.lo κ + Pal.len
theorem slP_gap {Pal : Palette} {L : ℕ} {Q₀ : Box} (hf : Pal.lo Pal.N ≤ Q₀.len / 2 ^ L) {a b : Action} (ha : SlP Pal L Q₀ a) (hb : SlP Pal L Q₀ b) (hne : ax a.f ≠ ax b.f) : Pal.gap ≤ |a.t - b.t| := by
  obtain ⟨k, κ, h1, h2, h3, h4⟩ := ha; obtain ⟨k', κ', g1, g2, g3, g4⟩ := hb
  have hg := Pal.hgap
  have far : ∀ {k k' κ κ' : ℕ} {t t' : ℝ}, κ < Pal.N → t ≤ tplane Q₀ L k + Pal.lo κ + Pal.len → tplane Q₀ L k' + Pal.lo κ' ≤ t' → k < k' → Pal.gap ≤ t' - t := fun {k k' κ κ' t t'} a1 a2 a3 a4 => by
    have b1 := tplane_lt Q₀ L a4; have b2 := lo_mono Pal a1; have b3 := lo_ge Pal κ'; linarith
  have near : ∀ {k κ κ' : ℕ} {t t' : ℝ}, t ≤ tplane Q₀ L k + Pal.lo κ + Pal.len → tplane Q₀ L k + Pal.lo κ' ≤ t' → κ < κ' → Pal.gap ≤ t' - t := fun a2 a3 a4 => by
    have b2 := lo_mono Pal a4; linarith
  rcases lt_trichotomy k k' with h | rfl | h
  · rw [abs_sub_comm]; exact (far h1 h4 g3 h).trans (le_abs_self _)
  · rcases lt_trichotomy κ κ' with h | rfl | h
    · rw [abs_sub_comm]; exact (near h4 g3 h).trans (le_abs_self _)
    · exact absurd (h2.symm.trans g2) hne
    · exact (near g4 h3 h).trans (le_abs_self _)
  · exact (far g1 g4 h3 h).trans (le_abs_self _)
/-- the invariant -/
structure Nd (Pal : Palette) (P : Params) (c : DConst) (Q₀ : Box) (l₀ : Record) (G : Finset ℝ) (δ Y An M : ℝ) (e i : ℕ) (W : Box) (r : Record) (I : Finset Face) (u : Face → ℝ) (em : Tile → Tile) : Prop where
  near : Near c W
  s : W.s = Q₀.s / 2 ^ i
  wf : WellFormed W r
  foot : ∀ a ∈ r.acts, a.foot = faceFoot a.f a.u.x a.t
  dep : ∀ a ∈ r.acts, faceDepth W a.f a.u.x a.t ≤ 8
  net : netCount W r = 0
  par : netParity W r = 0
  opp : ¬ (.x1lo ∈ I ∧ .x1hi ∈ I) ∧ ¬ (.x2lo ∈ I ∧ .x2hi ∈ I) ∧ ¬ (.tlo ∈ I ∧ .thi ∈ I) ∨ i = 0
  reg : ∀ f ∉ I, RegFace Pal P W r f (u f)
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
  fl : ∀ T ∈ allTiles P.B W, T.j + i ≤ e → |flux P W r T| ≤ Y
  nac : (r.acts.length : ℝ) ≤ M
  depE : ∀ a ∈ r.acts, a.f ∈ I → faceDepth W a.f a.u.x a.t = faceDepth Q₀ a.f a.u.x a.t
variable {Pal : Palette} {P : Params} {c : DConst} {Q₀ : Box} {l₀ : Record} {G : Finset ℝ} {δ Y An M' : ℝ} {e i : ℕ} {W : Box} {r : Record} {I : Finset Face} {u : Face → ℝ} {em : Tile → Tile}
  {J : ℕ} {f : E12 → ℤ} {N : LE → ℕ → ℕ × ℕ → ℤ} {M : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} {w : E12 → ℝ} {b : E12 → ZMod 2} {s : (mkD J N b).K → ℝ}
/-- a face of the box is standard for the child -/
theorem reg_ch (h : Big W) {v : V8} {q : Record} {g : Face} {y : ℝ} (hB : 0 < P.B) (hs : 2 * (P.B : ℝ) ≤ W.s) (hg : g ∈ IF v) (hr : RegFace Pal P W r g y) (hE : RawEmb P.B W r (ch W v) q (IF v) (emb v)) : RegFace Pal P (ch W v) q g y := by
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
    rwa [(flux_of_raw h1 h4 h5 h6).1, h3] at this
theorem ax_Fc (d i : Fin 2) : ax (Fc d i) = d := by unfold Fc; rcases f2 d with rfl | rfl <;> rcases f2 i with rfl | rfl <;> rfl
theorem hv_len (B : Box) (L : List Ev) : (hv B L).length ≤ L.length := by
  have : ∀ y, (hv1 B y).length ≤ 1 := fun y => by unfold hv1; split <;> (try split_ifs) <;> simp
  unfold hv; induction L with
  | nil => simp
  | cons y L ih => rw [List.flatMap_cons, List.length_append, List.length_cons]; have := this y; omega
theorem emb_inj (h : Big W) {v v' : V8} {T T' : Tile} (hj : T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j) (hj' : T'.k1 < 2 ^ T'.j ∧ T'.k2 < 2 ^ T'.j) (hf : tch v T.f) (hf' : tch v' T'.f) (he : emb v T = emb v' T') : v = v' ∧ T = T' := by
  have e1 : T.f = T'.f := by rw [← emb_f v T, he, emb_f]
  have e2 : T.j = T'.j := by have := congrArg Tile.j he; rw [emb_j, emb_j] at this; omega
  obtain ⟨tf, j, a, b⟩ := T; obtain ⟨tf', j', a', b'⟩ := T'
  obtain ⟨x, y, z⟩ := v; obtain ⟨x', y', z'⟩ := v'
  simp only at e1 e2 hj hj'; subst e1; subst e2
  obtain ⟨h1, h2⟩ := hj; obtain ⟨h3, h4⟩ := hj'
  have key : ∀ (p q : Fin 2) (k l : ℕ), k < 2 ^ j → l < 2 ^ j → 2 ^ j * (p : ℕ) + k = 2 ^ j * q + l → p = q ∧ k = l := fun p q k l hk hl hh => by
    rcases f2 p with rfl | rfl <;> rcases f2 q with rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one, zero_add] at hh
    · exact ⟨rfl, hh⟩
    · omega
    · omega
    · exact ⟨rfl, by omega⟩
  cases tf <;> simp only [tch] at hf hf' <;> simp only [emb, Tile.mk.injEq, true_and] at he <;> obtain ⟨he1, he2⟩ := he <;>
    obtain ⟨rfl, rfl⟩ := key _ _ _ _ h1 h3 he1 <;> obtain ⟨rfl, rfl⟩ := key _ _ _ _ h2 h4 he2 <;> rw [hf, hf'] <;> exact ⟨rfl, rfl⟩
end FH.QG.SH
