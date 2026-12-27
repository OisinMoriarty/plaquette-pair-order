/-
FH.SH_Leaf: the cells of the coarse grid of Lemma D.20: the root satisfies `Nd` (`nd_root`), and a cell with the invariant `Nd` has the lower bound of (P5) or, with raw faces, of Lemma D.8′ (`leaf`). No axioms, no `sorry`.
-/
import FH.SH_Root
import FH.X_Raw
import FH.HX_WP
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop} {H : ℝ≥0∞} {Q : Box} {lam : Record} {e : ℕ} {k : Tile → ℤ} {N : ℕ} {u : Fin N → Unit1} {f : Fin N → Face} {s t : Fin N → ℝ}
/-- all times of a record -/
def tms (r : Record) : Finset ℝ := (r.acts.map fun a => a.t).toFinset
theorem near_cube {P : Params} (hd : D1 P c) (hQ : Q.IsCube) (hs : 0 ≤ Q.s) : Near c Q := by
  obtain ⟨h0, h1, h2, h3⟩ := hQ
  have hc := hd.cPb; have hb := B8 hd; have hk := hd.k0; norm_num [b₀] at hc
  have hK : (128 : ℝ) ≤ Kn c Q.s := le_min (by linarith) (by linarith)
  have h2' : |(Q.L1 : ℝ) - Q.s| ≤ 128 := by norm_num [b₀] at h2; exact h2
  exact ⟨h0, h2'.trans hK, by rw [← h1]; exact h2'.trans hK, by rw [h3, sub_self, abs_zero]; linarith⟩
theorem nd_root {P : Params} (h : Pn P c H Q lam e k c.Csep u f s t) {δ An : ℝ} : Nd Pal P c Q (addPins lam u f t) (tms (addPins lam u f t)) δ (2 * 4 ^ e) An (2 * Q.s ^ (2 + 3 * P.σ)) e 0 Q (addPins lam u f t) Finset.univ (fun _ => 0) id := by
  have hA := added_addPins u f t h.adm.1.2.1
  have hAd := h.added
  have hq : 0 < qAp P Q.s := Real.exp_pos _
  have hx : 0 < Q.s ^ (-c.Csep) := Real.rpow_pos_of_pos h.Dpos _
  have addm : ∀ a ∈ (addPins lam u f t).acts, a.kind = .added → a ∈ (addPins lam u f t).added := fun a ha hk => by unfold Record.added; exact List.mem_filter.2 ⟨ha, by simpa using hk⟩
  have clkm : ∀ a ∈ (addPins lam u f t).acts, a.kind ≠ .added → a.t ∈ (addPins lam u f t).clock := fun a ha hk => by unfold Record.clock; exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simpa using hk⟩, rfl⟩
  refine { near := near_cube h.d1 h.cube h.Dpos.le, s := by simp, wf := h.wf, foot := fun a ha => ?_, dep := fun a ha => ?_, net := h.net, par := h.par, opp := .inr rfl, reg := fun g hg => absurd (Finset.mem_univ g) hg, anch := fun g hg => absurd (Finset.mem_univ g) hg, raw := fun T hT _ => ⟨hT, rfl, rfl, rfl, rfl, fun _ => rfl, fun x _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩, emj := fun T => rfl, inj := fun T _ T' _ _ _ he => he, sub := List.filter_sublist, half := fun a _ hf => absurd (Finset.mem_univ _) hf, planes := fun k hk => ⟨k, hk, rfl⟩, pne := fun a ha k hk => ?_, sepG := fun a _ hf => absurd (Finset.mem_univ _) hf, pair := List.pairwise_of_forall fun a b hf => absurd (Finset.mem_univ _) hf, site := List.pairwise_of_forall fun a b hf => absurd (Finset.mem_univ _) hf, slot := fun a _ hf => absurd (Finset.mem_univ _) hf, fl := fun T hT hj => ?_, nac := h.lenA, depE := fun a _ _ => rfl }
  · by_cases hk : a.kind = .added
    · exact hAd.foot a (addm a ha hk)
    · have := (h.wf a ha).2.2.2.2 hk
      revert this; cases a.f <;> simp only [faceFoot] <;> first | exact fun h => h.1 | exact fun h => h
  · by_cases hk : a.kind = .added
    · linarith [(hAd.near a (addm a ha hk)).2]
    · by_cases hk' : a.kind = .cap
      · rw [addPins_acts, List.mem_append] at ha
        rcases ha with ha | ha
        · exact h.adm.2 a ha hk'
        · exact absurd (pinList_added u f t ha) hk
      · have hk2 : a.kind = .half := by cases hh : a.kind <;> simp_all
        rw [half_depth h.wf ha hk2]; norm_num
  · by_cases hk' : a.kind = .added
    · exact FH.X.ne_of_sep hx (hAd.sepPlane a (addm a ha hk') k hk)
    · exact FH.X.ne_of_sep hq (h.root.2.1.2 _ (clkm a ha hk') k hk)
  · obtain ⟨h1, h2⟩ := mem_allTiles hT
    refine (h.coarse (e - T.j) T.j (by omega) T h2).trans ?_
    have : (4 : ℝ) ^ (e - T.j) ≤ 4 ^ e := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
open Classical in
/-- the cost of a raw tile -/
def gt (P : Params) (Q : Box) (l : Record) (T : Tile) : ℝ := if Bad P (2 * P.h₀) Q l T then 0 else flux P Q l T ^ 2 / T.width Q
theorem gt_nn {P : Params} {Q : Box} (h : 0 < Q.s) (l : Record) (T : Tile) : 0 ≤ gt P Q l T := by unfold gt; split_ifs; exact le_rfl; unfold Tile.width; positivity
theorem rs_root {P : Params} (h : Pn P c H Q lam e k c.Csep u f s t) : RS P.B e 0 (gt P Q (addPins lam u f t)) Q Finset.univ id ≤ 10 * ((2 : ℝ) ^ (-P.σ)) ^ e * TT P H Q.s + 192 * Q.s ^ 2 := by
  classical
  refine le_trans (le_of_eq ?_) h.visited
  unfold RS
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold gt; simp only [Finset.mem_univ, true_and, add_zero, id]
  by_cases h1 : e ≤ T.j <;> by_cases h2 : Bad P (2 * P.h₀) Q (addPins lam u f t) T <;> simp [h1, h2]
/-- error of one cell, without the raw sum -/
def eA (L C3 K' rs An σ ζ T D : ℝ) : ℝ := L * (1 + 2 * C3) * (An ^ 2 * D ^ 3 + D ^ 2 + D ^ (2 + 20 * σ)) +
  K' * (D ^ (4 * σ) * ((1 + D ^ (2 * σ)) * (D ^ 2 + D ^ (-(9 * σ)) * T) + D ^ (-(9 * σ)) * T) + (max rs (2 * D ^ ζ)) * D ^ σ * T / D + D ^ 2 * (1 + Real.log D))
set_option maxHeartbeats 2000000 in
/-- **the cells** -/
theorem leaf {S : State} (hS : MOk P₀ c S) {O : Params → Box → Record → Prop} {L K' L₀ C₁ Cρ cH : ℝ} (hL : 0 ≤ L) (hK' : 0 ≤ K')
    (hraw : ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face) (v : Face → ℝ) (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
      0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → P5At c Pal L S W.s → Near c W →
      2 * (P₀.B : ℝ) ≤ W.s → ext.ok W lamW → I.Nonempty → (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
      O S.P Q lam → RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I → CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-c.Csep) ≤ |a.t - t|) →
      FH.X.SlotsC Pal S.P c.Csep (2 * (P₀.B : ℝ)) ζ₀ Q lam W lamW I → (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
      RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → 0 ≤ Ha → Ha ≤ min cH (c.hstar / (2 * max c.Cra 1)) →
      (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
      lower (S.P.p * W.vol - L * (|C₁| + |Cρ|) * (T0 ^ 2 * W.s ^ 3 + N0 ^ 2 * W.s ^ 3 + W.s ^ 2 + rawSum S.P h W lamW I + W.s ^ (2 + 20 * S.P.σ)) -
        K' * (Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + badVol S.P h W lamW I) + EL) + (max (2 * (P₀.B : ℝ)) (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + Q.s ^ 2 * (1 + Real.log Q.s)))
        (Zfree S 0 ext W lamW))
    (h : Pn S.P c H Q lam e k c.Csep u f s t) (hO : O S.P Q (addPins lam u f t)) (h5 : P5At c Pal L S Q.s) (he : 1 ≤ e) (hL0 : L₀ ≤ Q.s) (hb1 : 2 * (P₀.B : ℝ) < Q.s / 2 ^ e) (hb3 : 3 * Q.s ^ S.P.ζ ≤ Q.s / 2 ^ e) (h9 : 2 ≤ Q.s ^ S.P.σ)
    {δ Y An M : ℝ} (hδ : Q.s ^ (-c.Csep) ≤ δ) (hAn0 : 0 ≤ An) (hAn : An ≤ min cH (c.hstar / (2 * max c.Cra 1))) (hAs : An ≤ c.hstar)
    {W : Box} {r : Record} {I : Finset Face} {v : Face → ℝ} {em : Tile → Tile} (n : Nd Pal S.P c Q (addPins lam u f t) (tms (addPins lam u f t)) δ Y An M e e W r I v em) :
    lower (S.P.p * W.vol - eA L (|C₁| + |Cρ|) K' (2 * (P₀.B : ℝ)) An S.P.σ S.P.ζ (TT S.P H Q.s) Q.s - L * (|C₁| + |Cρ|) * RS S.P.B e e (gt S.P Q (addPins lam u f t)) W I em) (Zfree S 0 .open_ W r) := by
  classical
  have hD := h.Dpos; have hD1 := h.D1'; have hT := h.T0; have hb8 := h.b8; have hσ := h.exp.σpos
  have eB : S.P.B = P₀.B := hS.same.B
  have hWs := n.s
  have hWD : W.s ≤ Q.s := by rw [hWs]; exact div_le_self hD.le (one_le_pow₀ (by norm_num))
  have hW0 : 0 < W.s := by rw [hWs]; positivity
  have hWB : (S.P.B : ℝ) ≤ W.s := by rw [hWs, eB]; have : (0:ℝ) ≤ P₀.B := by positivity
                                     linarith
  set C3 := |C₁| + |Cρ| with hC3
  have hC30 : 0 ≤ C3 := by positivity
  have hlog : 0 ≤ Real.log Q.s := Real.log_nonneg hD1
  have hpw : W.s ^ (2 + 20 * S.P.σ) ≤ Q.s ^ (2 + 20 * S.P.σ) := Real.rpow_le_rpow hW0.le hWD (by linarith)
  have hJ3 : An ^ 2 * W.s ^ 3 ≤ An ^ 2 * Q.s ^ 3 := by gcongr
  have hJ2 : W.s ^ 2 ≤ Q.s ^ 2 := by gcongr
  have hopp := n.opp.resolve_right (by omega)
  have hRS0 : 0 ≤ RS S.P.B e e (gt S.P Q (addPins lam u f t)) W I em := Finset.sum_nonneg fun T _ => gt_nn hD _ _
  set X := Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + Q.s ^ (-(9 * S.P.σ)) * TT S.P H Q.s) + Q.s ^ (-(9 * S.P.σ)) * TT S.P H Q.s) + (max (2 * (P₀.B : ℝ)) (2 * Q.s ^ S.P.ζ)) * Q.s ^ S.P.σ * TT S.P H Q.s / Q.s + Q.s ^ 2 * (1 + Real.log Q.s) with hX
  have hX0 : 0 ≤ X := by positivity
  have heA : eA L C3 K' (2 * (P₀.B : ℝ)) An S.P.σ S.P.ζ (TT S.P H Q.s) Q.s = L * (1 + 2 * C3) * (An ^ 2 * Q.s ^ 3 + Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ)) + K' * X := rfl
  rw [heA]
  have hp5 : P5At c Pal L S W.s := fun Q' l' v' J' e' b1 b2 b3 => h5 Q' l' v' J' e' b1 b2 (b3.trans hWD)
  by_cases hI : I.Nonempty
  · have eI : ∀ {T}, T ∈ allTiles S.P.B W → T.f ∈ I → Bad S.P (2 * S.P.h₀) W r T → Bad S.P (2 * S.P.h₀) Q (addPins lam u f t) (em T) := fun {T} hT hf hb => by
      obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := n.raw T hT hf
      exact bad_of_raw b1 b3 b4 b5 b6 hb
    have eI' : ∀ {T}, T ∈ allTiles S.P.B W → T.f ∈ I → Bad S.P (2 * S.P.h₀) Q (addPins lam u f t) (em T) → Bad S.P (2 * S.P.h₀) W r T := fun {T} hT hf hb => by
      obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := n.raw T hT hf
      refine bad_of_raw b1.symm b3.symm b4.symm (fun ht => (b5 (b1 ▸ ht)).symm) (fun x hx => ?_) hb
      have hx' : (em T).f.temporal = true → x ∈ T.sites W := fun ht => b5 (b1 ▸ ht) ▸ hx
      exact ⟨fun h => ((b6 x (hx' (by rw [h]; rfl))).1 (b1.symm.trans h)).symm, fun h => ((b6 x (hx' (by rw [h]; rfl))).2 (b1.symm.trans h)).symm⟩
    have addI : ∀ a ∈ r.added, a ∈ r.acts ∧ a.kind = .added ∧ a.f ∈ I := fun a ha => by
      unfold Record.added at ha; obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
      have a2 : a.kind = .added := by simpa using a2
      refine ⟨a1, a2, ?_⟩; by_contra hc; have := n.half a a1 hc; rw [a2] at this; exact absurd this (by decide)
    have subA : r.added.Sublist (addPins lam u f t).added := by
      have h1 := n.sub.filter (fun a => decide (a.kind = .added))
      rw [List.filter_filter] at h1
      unfold Record.added
      have e0 : r.acts.filter (fun a => decide (a.kind = .added)) = r.acts.filter (fun a => decide (a.kind = .added) && decide (a.f ∈ I)) := List.filter_congr fun a ha => by
        by_cases hk : a.kind = .added
        · have := (addI a (by unfold Record.added; exact List.mem_filter.2 ⟨ha, by simpa using hk⟩)).2.2
          simp [hk, this]
        · simp [hk]
      rw [e0]; exact h1
    have hAd := h.added
    have mtm : ∀ {x}, x ∈ (addPins lam u f t).acts → x.t ∈ tms (addPins lam u f t) := fun {x} hx => List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    have sep : FH.X.SepC Pal S.P c.Csep Q (addPins lam u f t) W r I := by
      refine ⟨⟨fun a ha hf => ⟨fun q hq => ?_, fun k hk => hδ.trans ((n.sepG a ha hf.1).2 k hk)⟩, n.pair.imp fun h1 h2 h3 => hδ.trans (h1 h2.1 h3.1)⟩, fun a ha hf b hb => ?_, n.half, n.planes, fun a ha _ => n.dep a ha, fun a ha => hAd.pin a (subA.subset ha), fun a ha => ?_, fun a ha => n.foot a (addI a ha).1, hAd.sepSelf.sublist subA, fun a ha => hAd.sepClock a (subA.subset ha), fun a ha k hk => ?_, n.site⟩
      · unfold Record.clock at hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
        exact hδ.trans ((n.sepG a ha hf.1).1 _ (mtm (List.mem_filter.1 hx).1))
      · unfold Record.added at hb
        exact hδ.trans ((n.sepG a ha hf.1).1 _ (mtm (List.mem_filter.1 hb).1))
      · obtain ⟨a1, -, a3⟩ := addI a ha
        rw [n.depE a a1 a3]; exact hAd.near a (subA.subset ha)
      · obtain ⟨k', g1, g2⟩ := n.planes k hk
        rw [g2]; exact hAd.sepPlane a (subA.subset ha) k' g1
    have hbox : RawBox Pal S.P (2 * S.P.h₀) W r I v := by
      refine ⟨n.wf, n.reg, n.net, n.par, hopp, fun T hT hf hb => ?_⟩
      have hTm : T ∈ allTiles S.P.B W := Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), hT⟩
      have h1 := h.badw (n.raw T hTm hf).1 (eI hTm hf hb)
      rw [(n.raw T hTm hf).2.2.2.1] at h1
      unfold Tile.width at h1; rw [(mem_tilesAt_D.1 hT).1, pow_zero, div_one, hWs] at h1
      have : 0 < Q.s ^ S.P.ζ := by positivity
      linarith
    have res := hraw (2 * S.P.h₀) 2 Q W (addPins lam u f t) r I v An An An S.P.ζ (Q.s ^ (-(9 * S.P.σ)) * TT S.P H Q.s) (TT S.P H Q.s) .open_ (by linarith [h.d1.h0pos]) le_rfl (by norm_num) le_rfl hL0 hWD hp5 n.near
      (by rw [hWs]; exact hb1.le) trivial hI (Or.inl rfl) hT (by positivity) hO h.root n.raw.rawFrom hAd.condQ (fun a ha => hAd.sepClock a (subA.subset ha)) ⟨by rw [hWs]; exact hb1, by rw [hWs]; exact hb3, sep⟩
      (fun T hT hf hb => by have := h.badw (n.raw T hT hf).1 (eI hT hf hb); rw [(n.raw T hT hf).2.2.2.1] at this; exact this.le) hbox n.anch hAn0 hAn (fun f hf _ => n.anch f hf) (fun f hf _ => n.anch f hf)
    refine le_trans ?_ res
    rw [EReal.coe_le_coe_iff]
    have r1 : rawSum S.P (2 * S.P.h₀) W r I = RS S.P.B e e (gt S.P Q (addPins lam u f t)) W I em := by
      unfold rawSum RS
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T hT => ?_
      by_cases hf : T.f ∈ I
      · obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := n.raw T hT hf
        unfold gt
        by_cases hb : Bad S.P (2 * S.P.h₀) W r T
        · have := eI hT hf hb; simp [hf, hb, this]
        · have : ¬ Bad S.P (2 * S.P.h₀) Q (addPins lam u f t) (em T) := fun hc => hb (eI' hT hf hc)
          simp only [hf, hb, this, not_false_eq_true, and_self, if_true, if_false, true_and, (show e ≤ T.j + e by omega)]
          rw [(flux_of_raw (P := S.P) b1 b4 b5 b6).1, b3]
      · simp [hf]
    have r2 : badVol S.P (2 * S.P.h₀) W r I ≤ Q.s ^ (-(9 * S.P.σ)) * TT S.P H Q.s := by
      refine le_trans ?_ (h.badv h9)
      unfold badVol
      have e1 : ∀ T ∈ (allTiles S.P.B W).filter (fun T => T.f ∈ I ∧ Bad S.P (2 * S.P.h₀) W r T), T.width W ^ 3 = (em T).width Q ^ 3 := fun T hT => by
        obtain ⟨b1, b2, -⟩ := Finset.mem_filter.1 hT; rw [(n.raw T b1 b2).2.2.2.1]
      rw [Finset.sum_congr rfl e1, ← Finset.sum_image (f := fun T => T.width Q ^ 3) (g := em) fun T hT T' hT' he => ?_]
      · refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ => by unfold Tile.width; positivity
        obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hT
        obtain ⟨b1, b2, b3⟩ := Finset.mem_filter.1 hT'
        exact Finset.mem_filter.2 ⟨(n.raw T' b1 b2).1, eI b1 b2 b3⟩
      · obtain ⟨b1, b2, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hT); obtain ⟨d1, d2, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hT')
        exact n.inj T b1 T' d1 b2 d2 he
    rw [r1]
    set R := RS S.P.B e e (gt S.P Q (addPins lam u f t)) W I em
    have q1 : K' * (Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + badVol S.P (2 * S.P.h₀) W r I) + Q.s ^ (-(9 * S.P.σ)) * TT S.P H Q.s) + (max (2 * (P₀.B : ℝ)) (2 * Q.s ^ S.P.ζ)) * Q.s ^ S.P.σ * TT S.P H Q.s / Q.s + Q.s ^ 2 * (1 + Real.log Q.s)) ≤ K' * X := by rw [hX]; gcongr
    have q2 : L * C3 * (An ^ 2 * W.s ^ 3 + An ^ 2 * W.s ^ 3 + W.s ^ 2 + R + W.s ^ (2 + 20 * S.P.σ)) ≤ L * C3 * (2 * (An ^ 2 * Q.s ^ 3 + Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ)) + R) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 0 ≤ Q.s ^ (2 + 20 * S.P.σ) := by positivity
      have := sq_nonneg Q.s; linarith
    have q3 : 0 ≤ L * (An ^ 2 * Q.s ^ 3 + Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ)) := by positivity
    nlinarith
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hI
    have hreg : Regular Pal S.P W r v := ⟨n.wf, fun a ha => n.half a ha (Finset.notMem_empty _), fun f => n.reg f (Finset.notMem_empty _), n.site.imp fun h1 h2 => h1 (Finset.notMem_empty _) (Finset.notMem_empty _) h2, n.net, n.par⟩
    have res := hp5 W r v An .open_ n.near hWB le_rfl trivial hreg (fun f => n.anch f (Finset.notMem_empty _)) hAs
    refine le_trans ?_ res
    rw [EReal.coe_le_coe_iff]
    unfold Wc
    have q1 : L * (An ^ 2 * W.s ^ 3 + W.s ^ (2 + 20 * S.P.σ)) ≤ L * (An ^ 2 * Q.s ^ 3 + Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ)) := by have := sq_nonneg Q.s; gcongr; linarith
    have q3 : 0 ≤ L * C3 * (An ^ 2 * Q.s ^ 3 + Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ)) := by positivity
    have q4 : 0 ≤ K' * X := by positivity
    have q5 : 0 ≤ L * C3 * RS S.P.B e e (gt S.P Q (addPins lam u f t)) W ∅ em := by positivity
    nlinarith
end FH.QG.SH
