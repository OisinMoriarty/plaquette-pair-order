/-
FH.X_D8: second repair (`SiteGap`, the palette gap, is new; the rest is FH.Y-D8): **corrected Lemma D.8′** (the working text.md, l. 3245-3254) and the test with coincident times.
`SepC` lists, clause by clause, what the text asks of the times and of the added actions of the box `W` (with record `lamW`) over the root box `Q` (with record `lam`):
* std       "at polynomial distance `L^{-C}` from all raw times, planes and each other" (`SepNew`: clock list, planes, each other);
* stdAdded  the same for the added actions of the raw record: they are raw times too;
* stdHalf   standard faces carry standard ports, i.e. half-actions (Definition D.5): no cap and no added action on a standard face;
* planes    "the elementary time planes of `W` are planes of" the grid of the root box;
* caps      caps lie near their face (Lemma B.3);
* pin, near, foot, self, clock, plane   "added actions as in Theorem D.17: ... their times have distance at least `L^{-C}` from each other, from the clock list
            and from the elementary time planes", in the elementary cell over their tile. Condition (Q) is `CondQ` of the root (hypothesis of its own).
`SlotsC` adds "`w > r_*` and `w ≥ 3L^{ζ₀}`" ().
RESULT `times_ne`: under these hypotheses NO two prescribed actions of `W` on raw or new faces, of whatever kinds and at whatever sites, have the same time.
R3: `std`, `stdAdded` are asked of the new faces only (`NewF`), not of a face with given data opposite to the only raw face.
No axioms, no `sorry`.
-/
import FH.DX_Raw
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.X
open FH

/-- **NEW** (D.5, palette): two actions at one site on standard faces are at distance at least the gap of the palette ("crossings of one index in one
elementary cell act on disjoint sites"; disjoint slots with fixed gaps). `Regular.site` asks it of the children, so it must hold on the standard faces of `W`. -/
def SiteGap (Pal : Palette) (lamW : Record) (I : Finset Face) : Prop :=
  lamW.acts.Pairwise fun a b => a.f ∉ I → b.f ∉ I → a.u.x = b.u.x → Pal.gap ≤ |a.t - b.t|

/-- R3: the standard faces of `W` whose slots are chosen after the raw record and the planes ("new" in Lemma D.8′, l. 3248). A standard face `f` may carry GIVEN data only when its opposite face
is the only raw face: "a terminal that touches the raw face on some axis does not touch the face of `W` opposite to it" (l. 3254), so no terminal touches `f`. In Operation B the outer face
of a raw shell cell is of this kind; it lies on the boundary of the filled cube. -/
def NewF (I : Finset Face) (f : Face) : Prop := f ∉ I ∧ I ≠ {f.opp}
/-- `SepStd` for the new faces only: distance `L^{-Csep}` from the raw clock list, from the elementary time planes of `W`, and from each other -/
def SepNew (P : Params) (Csep : ℝ) (Q : Box) (lam : Record) (W : Box) (lamW : Record) (I : Finset Face) : Prop :=
  (∀ a ∈ lamW.acts, NewF I a.f → (∀ r ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - r|) ∧ ∀ k ≤ 2 ^ lastLevel P.B W.s, Q.s ^ (-Csep) ≤ |a.t - tplane W (lastLevel P.B W.s) k|) ∧
  lamW.acts.Pairwise fun a b => NewF I a.f → NewF I b.f → Q.s ^ (-Csep) ≤ |a.t - b.t|
theorem _root_.FH.SepStd.new {P : Params} {Csep : ℝ} {Q W : Box} {lam lamW : Record} {I : Finset Face} (h : SepStd P Csep Q lam W lamW I) : SepNew P Csep Q lam W lamW I :=
  ⟨fun a ha hf => h.1 a ha hf.1, h.2.imp fun h1 h2 h3 => h1 h2.1 h3.1⟩

/-- separation of the times of `W` and the conditions on its added actions; the distance is `L^{-Csep}`, `L = Q.s`. R3: `std`, `stdAdded` for the new faces only -/
structure SepC (Pal : Palette) (P : Params) (Csep : ℝ) (Q : Box) (lam : Record) (W : Box) (lamW : Record) (I : Finset Face) : Prop where
  std : SepNew P Csep Q lam W lamW I
  stdAdded : ∀ a ∈ lamW.acts, NewF I a.f → ∀ b ∈ lam.added, Q.s ^ (-Csep) ≤ |a.t - b.t|
  stdHalf : ∀ a ∈ lamW.acts, a.f ∉ I → a.kind = .half
  planes : ∀ i ≤ 2 ^ lastLevel P.B W.s, ∃ i' ≤ 2 ^ lastLevel P.B Q.s, tplane W (lastLevel P.B W.s) i = tplane Q (lastLevel P.B Q.s) i'
  caps : CapsNear W lamW
  pin : ∀ a ∈ lamW.added, pinMove a.u.a a.u.a' = true
  near : ∀ a ∈ lamW.added, 0 ≤ faceDepth W a.f a.u.x a.t ∧ faceDepth W a.f a.u.x a.t ≤ 4
  foot : ∀ a ∈ lamW.added, a.foot = faceFoot a.f a.u.x a.t
  self : lamW.added.Pairwise fun a b => Q.s ^ (-Csep) ≤ |a.t - b.t|
  clock : ∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|
  plane : ∀ a ∈ lamW.added, ∀ k ≤ 2 ^ lastLevel P.B W.s, Q.s ^ (-Csep) ≤ |a.t - tplane W (lastLevel P.B W.s) k|
  site : SiteGap Pal lamW I

/-- all conditions of the text that `D_8'_19` lacks -/
structure SlotsC (Pal : Palette) (P : Params) (Csep rs ζ₀ : ℝ) (Q : Box) (lam : Record) (W : Box) (lamW : Record) (I : Finset Face) : Prop where
  big : rs < W.s
  big3 : 3 * Q.s ^ ζ₀ ≤ W.s
  sep : SepC Pal P Csep Q lam W lamW I

/-- a larger exponent asks less -/
theorem SepC.mono {Pal : Palette} {P : Params} {C C' : ℝ} {Q W : Box} {lam lamW : Record} {I : Finset Face} (hQ : 1 ≤ Q.s) (hC : C ≤ C') (h : SepC Pal P C Q lam W lamW I) :
    SepC Pal P C' Q lam W lamW I := by
  have e : Q.s ^ (-C') ≤ Q.s ^ (-C) := Real.rpow_le_rpow_of_exponent_le hQ (neg_le_neg hC)
  exact ⟨⟨fun a ha hf => ⟨fun r hr => e.trans ((h.std.1 a ha hf).1 r hr), fun k hk => e.trans ((h.std.1 a ha hf).2 k hk)⟩,
      h.std.2.imp fun h1 h2 h3 => e.trans (h1 h2 h3)⟩, fun a ha hf b hb => e.trans (h.stdAdded a ha hf b hb), h.stdHalf, h.planes, h.caps, h.pin, h.near, h.foot,
    h.self.imp fun h1 => e.trans h1, fun a ha t ht => e.trans (h.clock a ha t ht), fun a ha k hk => e.trans (h.plane a ha k hk), h.site⟩

/-- the whole face as a tile -/
def top (f : Face) : Tile := ⟨f, 0, 0, 0⟩
theorem top_mem (B : ℕ) (Q : Box) (f : Face) : top f ∈ allTiles B Q := by
  refine Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), ?_⟩
  simp [tilesAt, top]

/-- the foot of an action whose site and time are in the box lies on the face -/
theorem foot_top {Q : Box} {x : Site} {t : ℝ} (hx : x ∈ Q.sites) (h0 : Q.t0 < t) (h1 : t < Q.t1) (f : Face) : faceFoot f x t ∈ (top f).region Q := by
  simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at hx
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  have b1 : (Q.x1 : ℝ) ≤ x.1 := by exact_mod_cast a1
  have b2 : (x.1 : ℝ) < Q.x1 + Q.L1 := by exact_mod_cast a2
  have b3 : (Q.x2 : ℝ) ≤ x.2 := by exact_mod_cast a3
  have b4 : (x.2 : ℝ) < Q.x2 + Q.L2 := by exact_mod_cast a4
  have b5 : t < Q.t0 + Q.len := h1
  cases f <;> simp [faceFoot, Tile.region, top, ivl1, ivl2, ivlt, xplane, tplane] <;> constructor <;> constructor <;> linarith

theorem foot_of {Q : Box} {lam : Record} (hw : WellFormed Q lam) {a : Action} (ha : a ∈ lam.acts) (hf : a.kind = .added → a.foot = faceFoot a.f a.u.x a.t) :
    a.foot ∈ (top a.f).region Q := by
  obtain ⟨h1, h2, h3, -, h5⟩ := hw a ha
  have : a.foot = faceFoot a.f a.u.x a.t := by
    by_cases hk : a.kind = .added
    · exact hf hk
    · have := h5 hk
      revert this
      cases a.f <;> simp [faceFoot] <;> tauto
  rw [this]; exact foot_top h1 h2 h3 _

/-- the actions of `W` on one raw face are, with multiplicity and order, actions of the root -/
theorem raw_sub {Pal : Palette} {P : Params} {Csep : ℝ} {Q W : Box} {lam lamW : Record} {I : Finset Face} (hraw : RawFrom P.B Q lam W lamW I) (hw : WellFormed W lamW)
    (hs : SepC Pal P Csep Q lam W lamW I) {l : List Action} (hl : l.Sublist lamW.acts) {f : Face} (hf : f ∈ I) (h : ∀ a ∈ l, a.f = f) : l.Sublist lam.acts := by
  classical
  obtain ⟨T', -, -, -, -, e, -⟩ := hraw (top f) (top_mem _ _ _) hf
  have h1 : (l.filter fun a => a.f = (top f).f ∧ a.foot ∈ (top f).region W).Sublist (onTile W lamW (top f)) := by
    unfold onTile; exact hl.filter _
  rw [List.filter_eq_self.2] at h1
  · rw [← e] at h1; exact h1.trans List.filter_sublist
  · intro a ha
    have hm := hl.subset ha
    have := foot_of hw hm fun hk => hs.foot a (by unfold Record.added; exact List.mem_filter.2 ⟨hm, by simp [hk]⟩)
    rw [h a ha] at this
    simp only [decide_eq_true_eq]
    exact ⟨h a ha, this⟩

theorem ne_of_sep {x a b : ℝ} (hx : 0 < x) (h : x ≤ |a - b|) : a ≠ b := by
  rintro rfl; rw [sub_self, abs_zero] at h; linarith

/-- **Test with coincident times.** The hypotheses exclude that two prescribed actions of `W` have the same time: standard/standard, standard/raw clock, standard/added,
added/added, added/clock, clock/clock (half-action or cap, on one or on two raw faces). -/
theorem times_ne {Pal : Palette} {P : Params} {Csep : ℝ} {Q W : Box} {lam lamW : Record} {I : Finset Face} (hQ : 0 < Q.s) (h3 : test3 P Q lam) (hraw : RawFrom P.B Q lam W lamW I)
    (hw : WellFormed W lamW) (hs : SepC Pal P Csep Q lam W lamW I) : lamW.acts.Pairwise fun a b => a.f ∈ I ∨ NewF I a.f → b.f ∈ I ∨ NewF I b.f → a.t ≠ b.t := by
  have hx : 0 < Q.s ^ (-Csep) := Real.rpow_pos_of_pos hQ _
  have mem : ∀ a ∈ lamW.acts, a.f ∈ I → a ∈ lam.acts := fun a ha hf =>
    (raw_sub hraw hw hs (l := [a]) (List.singleton_sublist.2 ha) hf (by simp)).subset (by simp)
  have clk : ∀ a ∈ lam.acts, a.kind ≠ .added → a.t ∈ lam.clock := fun a ha hk => by
    unfold Record.clock; exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simpa using hk⟩, rfl⟩
  have add : ∀ {r : Record}, ∀ a ∈ r.acts, a.kind = .added → a ∈ r.added := fun a ha hk => by
    unfold Record.added; exact List.mem_filter.2 ⟨ha, by simpa using hk⟩
  -- standard against raw
  have sr : ∀ a ∈ lamW.acts, NewF I a.f → ∀ b ∈ lamW.acts, b.f ∈ I → a.t ≠ b.t := fun a ha hf b hb hg => by
    by_cases hk : b.kind = .added
    · exact ne_of_sep hx (hs.stdAdded a ha hf b (add b (mem b hb hg) hk))
    · exact ne_of_sep hx ((hs.std.1 a ha hf).1 _ (clk b (mem b hb hg) hk))
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab
  have ha : a ∈ lamW.acts := hab.subset (by simp)
  have hb : b ∈ lamW.acts := hab.subset (by simp)
  rintro (hf | hf) (hg | hg)
  · by_cases ka : a.kind = .added <;> by_cases kb : b.kind = .added
    · have h1 : ([a, b].filter fun a => a.kind = .added).Sublist lamW.added := by unfold Record.added; exact hab.filter _
      rw [List.filter_eq_self.2 (by simp [ka, kb])] at h1
      exact ne_of_sep hx (List.pairwise_iff_forall_sublist.1 hs.self h1)
    · exact ne_of_sep hx (hs.clock a (add a ha ka) _ (clk b (mem b hb hg) kb))
    · exact (ne_of_sep hx (hs.clock b (add b hb kb) _ (clk a (mem a ha hf) ka))).symm
    · by_cases hfg : a.f = b.f
      · have h1 := (raw_sub hraw hw hs hab hf (by simp [hfg])).filter fun a => a.kind ≠ .added
        rw [List.filter_eq_self.2 (by simp [ka, kb])] at h1
        have h2 : [a.t, b.t].Sublist lam.clock := by unfold Record.clock; exact h1.map (·.t)
        have := h3.1.1.sublist h2
        simpa using this
      · intro ht
        have hnd := h3.1.1
        unfold Record.clock at hnd
        have := List.inj_on_of_nodup_map hnd (List.mem_filter.2 ⟨mem a ha hf, by simpa using ka⟩) (List.mem_filter.2 ⟨mem b hb hg, by simpa using kb⟩) ht
        exact hfg (by rw [this])
  · exact (sr b hb hg a ha hf).symm
  · exact sr a ha hf b hb hg
  · exact ne_of_sep hx (List.pairwise_iff_forall_sublist.1 hs.std.2 hab hf hg)

variable (P₀ : Params) (c : DConst) (Pal : Palette)
open Classical in
/-- **Lemma D.8′, corrected**: `D_8'_19` with `SlotsC` in place of `SlotsOk`. -/
def D_8'_c : Prop := ∃ cH > 0, ∃ C₁ Cρ : ℝ, 0 ≤ C₁ ∧ 0 ≤ Cρ ∧ ∀ k : ℝ, KOk P₀ c k → ∀ rs Csep : ℝ, 2 * (P₀.B : ℝ) ≤ rs →
  ∃ CB C L₀ : ℝ, ∀ (S : State), MOk P₀ (c.kk k) S → ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face)
    (v : Face → ℝ) (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
    0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → Near (c.kk k) W →
    rs ≤ W.s → ext.ok W lamW → I.Nonempty →
    (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
    RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I →
    CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|) →
    SlotsC Pal S.P Csep rs ζ₀ Q lam W lamW I →
    (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
    RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → Ha ≤ cH →
    (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
    ∃ R : RawDec, RawDecOk Pal S.P (c.kk k) h rs C₁ Cρ W lamW I v Ha T0 N0 R ∧ DR.GlueDv S CB C₁ W lamW ext R ∧
      ∃ y : Fin R.nT → ℝ, (∀ t ∈ R.slots, ∀ i, ∀ e : Ext, e.ok (R.T i) (R.recT i t) →
          lower (y i) (Zfree S 0 e (R.T i) (R.recT i t))) ∧
        -∑ i, y i ≤ C * Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 +
            ∑ T ∈ (allTiles S.P.B W).filter (fun T => T.f ∈ I ∧ Bad S.P h W lamW T), T.width W ^ 3) + EL) +
          C * (max rs (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + C * rs ^ 3 * Q.s ^ 2 * Real.log Q.s

#print axioms times_ne
end FH.X
