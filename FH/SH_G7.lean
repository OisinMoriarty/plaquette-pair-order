/-
FH.SH_G7: Theorem D.17, *Layers at the true wall* and *Interior*: the root record satisfies `NdV` (`nd_rootV`); a cell of level `e` has the lower bound of (P5), or of Lemma D.8′ if it has raw faces (`leafV`); the sum of the visited tiles (`rs_rootV`). No axioms, no `sorry`.
-/
import FH.SH_G6
import FH.SH_Leaf
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Q : Box} {lam : Record} {e : ℕ}
theorem lenV {P : Params} {A₅ Cs : ℝ} {Q : Box} {lam : Record} (hA : ClassA P A₅ Cs Q lam) (hQ : Near c Q) : (lam.acts.length : ℝ) ≤ 2 * Q.s ^ (2 + 3 * P.σ) := by
  have h1 := hA.tests.2.1; unfold test2 at h1
  refine le_trans (le_of_eq ?_) h1
  have hf := FH.Fin.feetOn_of_wf lam hA.wf hA.added.foot
  have h2 := FH.Fin.onSum_level hQ.1 lam hf (fun _ => (1 : ℕ)) (lastLevel P.B Q.s)
  have h3 : ∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q lam T = lam.acts.length := by
    rw [Finset.sum_congr rfl fun T _ => FH.Fin.KP_eq Q lam T, h2]; simp
  exact_mod_cast h3.symm
/-- the root -/
theorem nd_rootV {P : Params} {A₅ Cs : ℝ} {Q : Box} {lam : Record} (hA : ClassA P A₅ Cs Q lam) (hcp : CapsNear Q lam) (hQ : Near c Q) (hs0 : 0 < Q.s) {a : ℝ} {g : K3 → Face → ℝ} {Y : ℝ} {e : ℕ}
    (hfl : ∀ T ∈ allTiles P.B Q, T.j ≤ e → |flux P Q lam T - a * me g (e - 0) (0, 0, 0) T.f T.j (T.k1, T.k2) * T.width Q ^ 2| ≤ Y) {δ An : ℝ} :
    NdV Pal P c Q lam (tms lam) δ a g Y An (2 * Q.s ^ (2 + 3 * P.σ)) e 0 (0, 0, 0) Q lam Finset.univ (fun _ => 0) id := by
  have hAd := hA.added
  have hq : 0 < qAp P Q.s := Real.exp_pos _
  have hx : 0 < Q.s ^ (-Cs) := Real.rpow_pos_of_pos hs0 _
  have addm : ∀ a ∈ lam.acts, a.kind = .added → a ∈ lam.added := fun a ha hk => by unfold Record.added; exact List.mem_filter.2 ⟨ha, by simpa using hk⟩
  have clkm : ∀ a ∈ lam.acts, a.kind ≠ .added → a.t ∈ lam.clock := fun a ha hk => by unfold Record.clock; exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simpa using hk⟩, rfl⟩
  refine { near := hQ, s := by simp, wf := hA.wf, foot := fun a ha => ?_, dep := fun a ha => ?_, net := hA.tests.1.2.2.2 rfl, par := hA.tests.1.2.2.1, opp := .inr rfl, reg := fun g hg => absurd (Finset.mem_univ g) hg, anch := fun g hg => absurd (Finset.mem_univ g) hg, raw := fun T hT _ => ⟨hT, rfl, rfl, rfl, rfl, fun _ => rfl, fun x _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩, emj := fun T => rfl, inj := fun T _ T' _ _ _ he => he, sub := List.filter_sublist, half := fun a _ hf => absurd (Finset.mem_univ _) hf, planes := fun k hk => ⟨k, hk, rfl⟩, pne := fun a ha k hk => ?_, sepG := fun a _ hf => absurd (Finset.mem_univ _) hf, pair := List.pairwise_of_forall fun a b hf => absurd (Finset.mem_univ _) hf, site := List.pairwise_of_forall fun a b hf => absurd (Finset.mem_univ _) hf, slot := fun a _ hf => absurd (Finset.mem_univ _) hf, fl := fun T hT hj => ?_, nac := lenV hA hQ, depE := fun a _ _ => rfl, idx := by refine ⟨?_, ?_, ?_⟩ <;> norm_num, ibd := fun g _ => by cases g <;> simp [Bdf], nc := fun h => absurd h (by norm_num) }
  · by_cases hk : a.kind = .added
    · exact hAd.foot a (addm a ha hk)
    · have := (hA.wf a ha).2.2.2.2 hk
      revert this; cases a.f <;> simp only [faceFoot] <;> first | exact fun h => h.1 | exact fun h => h
  · by_cases hk : a.kind = .added
    · linarith [(hAd.near a (addm a ha hk)).2]
    · by_cases hk' : a.kind = .cap
      · exact hcp a ha hk'
      · have hk2 : a.kind = .half := by cases hh : a.kind <;> simp_all
        rw [half_depth hA.wf ha hk2]; norm_num
  · by_cases hk' : a.kind = .added
    · exact FH.X.ne_of_sep hx (hAd.sepPlane a (addm a ha hk') k hk)
    · exact FH.X.ne_of_sep hq ((hA.tests.2.2.1).2 _ (clkm a ha hk') k hk)
  · exact hfl T hT (by omega)
theorem rs_rootV {P : Params} {A₅ Cs : ℝ} (he : ExpOk P) (hd : D1 P c) (hA : ClassA P A₅ Cs Q lam) (hB : (P.B : ℝ) ≤ Q.s) : RS P.B e 0 (gt P Q lam) Q Finset.univ id ≤ A₅ * (2 : ℝ) ^ (-(P.σ * e)) * TT P ⊤ Q.s := by
  classical
  refine le_trans (le_of_eq ?_) (visited_sum he hd hA hB e ((allTiles P.B Q).filter fun T => e ≤ T.j ∧ ¬ Bad P (2 * P.h₀) Q lam T) (Finset.filter_subset _ _) fun T hT => ?_)
  · unfold RS
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold gt; simp only [Finset.mem_univ, true_and, add_zero, id]
    by_cases h1 : e ≤ T.j <;> by_cases h2 : Bad P (2 * P.h₀) Q lam T <;> simp [h1, h2]
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hT
    exact ⟨h1, flux_le_of_good h2⟩
set_option maxHeartbeats 2000000 in
/-- **the cells** -/
theorem leafV {S : State} (hS : MOk P₀ c S) {O : Params → Box → Record → Prop} {L K' L₀ C₁ Cρ cH : ℝ} (hL : 0 ≤ L) (hK' : 0 ≤ K')
    (hraw : ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face) (v : Face → ℝ) (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
      0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → P5At c Pal L S W.s → Near c W →
      2 * (P₀.B : ℝ) ≤ W.s → ext.ok W lamW → I.Nonempty → (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
      O S.P Q lam → RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I → CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Cs) ≤ |a.t - t|) →
      FH.X.SlotsC Pal S.P Cs (2 * (P₀.B : ℝ)) ζ₀ Q lam W lamW I → (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
      RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → 0 ≤ Ha → Ha ≤ min cH (c.hstar / (2 * max c.Cra 1)) →
      (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
      lower (S.P.p * W.vol - L * (|C₁| + |Cρ|) * (T0 ^ 2 * W.s ^ 3 + N0 ^ 2 * W.s ^ 3 + W.s ^ 2 + rawSum S.P h W lamW I + W.s ^ (2 + 20 * S.P.σ)) -
        K' * (Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + badVol S.P h W lamW I) + EL) + (max (2 * (P₀.B : ℝ)) (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + Q.s ^ 2 * (1 + Real.log Q.s)))
        (Zfree S 0 ext W lamW))
    {A₅ Cs' : ℝ} (hA : ClassA S.P A₅ Cs Q lam) (hO : O S.P Q lam) (h5 : P5At c Pal L S Q.s) (hD1 : 1 ≤ Q.s) (he : 1 ≤ e) (hL0 : L₀ ≤ Q.s) (hb1 : 2 * (P₀.B : ℝ) < Q.s / 2 ^ e) (hb3 : 3 * Q.s ^ S.P.ζ ≤ Q.s / 2 ^ e)
    {δ a Y An M Z Ha : ℝ} {g : K3 → Face → ℝ} (hδ : Q.s ^ (-Cs) ≤ δ) (hHa0 : 0 ≤ Ha) (hAn : Ha ≤ min cH (c.hstar / (2 * max c.Cra 1))) (hAs : Ha ≤ c.hstar)
    (hterm : ∀ bv : ℝ, 0 ≤ bv → bv ≤ 2 * Q.s ^ (-10 * S.P.σ) * TT S.P ⊤ Q.s → Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + bv) + 2 * Q.s ^ (-10 * S.P.σ) * TT S.P ⊤ Q.s) + (max (2 * (P₀.B : ℝ)) (2 * Q.s ^ S.P.ζ)) * Q.s ^ S.P.σ * TT S.P ⊤ Q.s / Q.s + Q.s ^ 2 * (1 + Real.log Q.s) ≤ Z)
    {κ : K3} {W : Box} {r : Record} {I : Finset Face} {v : Face → ℝ} {em : Tile → Tile} (n : NdV Pal S.P c Q lam (tms lam) δ a g Y An M e e κ W r I v em) (hHa : ∀ f, |a * g κ f| + An ≤ Ha) :
    lower (S.P.p * W.vol - (2 * L * (1 + (|C₁| + |Cρ|)) * (Ha ^ 2 * (Q.s / 2 ^ e) ^ 3) + L * (1 + (|C₁| + |Cρ|)) * (Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ)) + K' * Z) - L * (|C₁| + |Cρ|) * RS S.P.B e e (gt S.P Q lam) W I em) (Zfree S 0 .open_ W r) := by
  classical
  have hD : 0 < Q.s := by linarith
  have hσ := hS.exp.σpos
  have hd := hS.d1
  have hb8 := B8 hd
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
  have regn : ∀ f ∉ I, RegFace Pal S.P W r f (a * g κ f + v f) := fun f hf => by
    have := n.reg f hf
    simp only [Nat.sub_self] at this
    exact ⟨this.lat, this.tem, this.r1⟩
  have anch : ∀ f ∉ I, |a * g κ f + v f| ≤ Ha := fun f hf => (abs_add_le _ _).trans ((add_le_add_left (n.anch f hf) _).trans (hHa f))
  have hJ2 : W.s ^ 2 ≤ Q.s ^ 2 := by gcongr
  have hopp := n.opp.resolve_right (by omega)
  have hRS0 : 0 ≤ RS S.P.B e e (gt S.P Q lam) W I em := Finset.sum_nonneg fun T _ => gt_nn hD _ _
  have hbv0 : 0 ≤ badVol S.P (2 * S.P.h₀) W r I := Finset.sum_nonneg fun T _ => by unfold Tile.width; positivity
  have hpW : 0 ≤ Q.s ^ (2 + 20 * S.P.σ) := by positivity
  rw [← hWs]
  have hp5 : P5At c Pal L S W.s := fun Q' l' v' J' e' b1 b2 b3 => h5 Q' l' v' J' e' b1 b2 (b3.trans hWD)
  by_cases hI : I.Nonempty
  · have eI : ∀ {T}, T ∈ allTiles S.P.B W → T.f ∈ I → Bad S.P (2 * S.P.h₀) W r T → Bad S.P (2 * S.P.h₀) Q lam (em T) := fun {T} hT hf hb => by
      obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := n.raw T hT hf
      exact bad_of_raw b1 b3 b4 b5 b6 hb
    have eI' : ∀ {T}, T ∈ allTiles S.P.B W → T.f ∈ I → Bad S.P (2 * S.P.h₀) Q lam (em T) → Bad S.P (2 * S.P.h₀) W r T := fun {T} hT hf hb => by
      obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := n.raw T hT hf
      refine bad_of_raw b1.symm b3.symm b4.symm (fun ht => (b5 (b1 ▸ ht)).symm) (fun x hx => ?_) hb
      have hx' : (em T).f.temporal = true → x ∈ T.sites W := fun ht => b5 (b1 ▸ ht) ▸ hx
      exact ⟨fun h => ((b6 x (hx' (by rw [h]; rfl))).1 (b1.symm.trans h)).symm, fun h => ((b6 x (hx' (by rw [h]; rfl))).2 (b1.symm.trans h)).symm⟩
    have addI : ∀ a ∈ r.added, a ∈ r.acts ∧ a.kind = .added ∧ a.f ∈ I := fun a ha => by
      unfold Record.added at ha; obtain ⟨a1, a2⟩ := List.mem_filter.1 ha
      have a2 : a.kind = .added := by simpa using a2
      refine ⟨a1, a2, ?_⟩; by_contra hc; have := n.half a a1 hc; rw [a2] at this; exact absurd this (by decide)
    have subA : r.added.Sublist lam.added := by
      have h1 := n.sub.filter (fun a => decide (a.kind = .added))
      rw [List.filter_filter] at h1
      unfold Record.added
      have e0 : r.acts.filter (fun a => decide (a.kind = .added)) = r.acts.filter (fun a => decide (a.kind = .added) && decide (a.f ∈ I)) := List.filter_congr fun a ha => by
        by_cases hk : a.kind = .added
        · have := (addI a (by unfold Record.added; exact List.mem_filter.2 ⟨ha, by simpa using hk⟩)).2.2
          simp [hk, this]
        · simp [hk]
      rw [e0]; exact h1
    have hAd := hA.added
    have mtm : ∀ {x}, x ∈ lam.acts → x.t ∈ tms lam := fun {x} hx => List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    have sep : FH.X.SepC Pal S.P Cs Q lam W r I := by
      refine ⟨⟨fun a ha hf => ⟨fun q hq => ?_, fun k hk => hδ.trans ((n.sepG a ha hf.1).2 k hk)⟩, n.pair.imp fun h1 h2 h3 => hδ.trans (h1 h2.1 h3.1)⟩, fun a ha hf b hb => ?_, n.half, n.planes, fun a ha _ => n.dep a ha, fun a ha => hAd.pin a (subA.subset ha), fun a ha => ?_, fun a ha => n.foot a (addI a ha).1, hAd.sepSelf.sublist subA, fun a ha => hAd.sepClock a (subA.subset ha), fun a ha k hk => ?_, n.site⟩
      · unfold Record.clock at hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
        exact hδ.trans ((n.sepG a ha hf.1).1 _ (mtm (List.mem_filter.1 hx).1))
      · unfold Record.added at hb
        exact hδ.trans ((n.sepG a ha hf.1).1 _ (mtm (List.mem_filter.1 hb).1))
      · obtain ⟨a1, -, a3⟩ := addI a ha
        rw [n.depE a a1 a3]; exact hAd.near a (subA.subset ha)
      · obtain ⟨k', g1, g2⟩ := n.planes k hk
        rw [g2]; exact hAd.sepPlane a (subA.subset ha) k' g1
    have hζ : Q.s ^ S.P.ζ ≤ W.s := by rw [hWs]; have : 0 < Q.s ^ S.P.ζ := by positivity
                                      linarith
    obtain ⟨hT, r1, r2, r3, r4, r5⟩ := D17_raw_hyps hS.exp hA hD1 n.raw.rawFrom (fun a ha => subA.subset ha) hζ
    have hbox : RawBox Pal S.P (2 * S.P.h₀) W r I (fun f => a * g κ f + v f) := ⟨n.wf, regn, n.net, n.par, hopp, r5⟩
    have res := hraw (2 * S.P.h₀) 2 Q W lam r I (fun f => a * g κ f + v f) Ha Ha Ha S.P.ζ (2 * Q.s ^ (-10 * S.P.σ) * TT S.P ⊤ Q.s) (TT S.P ⊤ Q.s) .open_ (by linarith [hd.h0pos]) le_rfl (by norm_num) le_rfl hL0 hWD hp5 n.near
      (by rw [hWs]; exact hb1.le) trivial hI (Or.inl rfl) hT (by positivity) hO r1 n.raw.rawFrom r2 r3 ⟨by rw [hWs]; exact hb1, by rw [hWs]; exact hb3, sep⟩
      r4 hbox anch hHa0 hAn (fun f hf _ => anch f hf) (fun f hf _ => anch f hf)
    refine le_trans ?_ res
    rw [EReal.coe_le_coe_iff]
    have r1' : rawSum S.P (2 * S.P.h₀) W r I = RS S.P.B e e (gt S.P Q lam) W I em := by
      unfold rawSum RS
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T hT => ?_
      by_cases hf : T.f ∈ I
      · obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := n.raw T hT hf
        unfold gt
        by_cases hb : Bad S.P (2 * S.P.h₀) W r T
        · have := eI hT hf hb; simp [hf, hb, this]
        · have : ¬ Bad S.P (2 * S.P.h₀) Q lam (em T) := fun hc => hb (eI' hT hf hc)
          simp only [hf, hb, this, not_false_eq_true, and_self, if_true, if_false, true_and, (show e ≤ T.j + e by omega)]
          rw [(flux_of_raw (P := S.P) b1 b4 b5 b6).1, b3]
      · simp [hf]
    have hB' : (S.P.B : ℝ) ≤ Q.s := hWB.trans hWD
    have rb := badVol_le hd hA hB' n.raw fun T T' b1 d1 b2 d2 he => n.inj T b1 T' b2 d1 d2 he
    have q1 := mul_le_mul_of_nonneg_left (hterm _ hbv0 rb) hK'
    rw [r1']
    set R := RS S.P.B e e (gt S.P Q lam) W I em
    have hw3 : 0 ≤ Ha ^ 2 * W.s ^ 3 := by positivity
    have q2 : L * C3 * (Ha ^ 2 * W.s ^ 3 + Ha ^ 2 * W.s ^ 3 + W.s ^ 2 + R + W.s ^ (2 + 20 * S.P.σ)) ≤ L * C3 * (2 * (Ha ^ 2 * W.s ^ 3) + (Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ)) + R) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
    have q3 : 0 ≤ L * (2 * (Ha ^ 2 * W.s ^ 3) + (Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ))) := by positivity
    linarith
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hI
    have hreg : Regular Pal S.P W r (fun f => a * g κ f + v f) := ⟨n.wf, fun a ha => n.half a ha (Finset.notMem_empty _), fun f => regn f (Finset.notMem_empty _), n.site.imp fun h1 h2 => h1 (Finset.notMem_empty _) (Finset.notMem_empty _) h2, n.net, n.par⟩
    have res := hp5 W r _ Ha .open_ n.near hWB le_rfl trivial hreg (fun f => anch f (Finset.notMem_empty _)) hAs
    refine le_trans ?_ res
    rw [EReal.coe_le_coe_iff]
    unfold Wc
    have hw3 : 0 ≤ Ha ^ 2 * W.s ^ 3 := by positivity
    have q0 := (hterm 0 le_rfl (by have : 0 ≤ TT S.P ⊤ Q.s := by { unfold TT; positivity }
                                   positivity))
    have hZ : 0 ≤ Z := le_trans (by have : 0 ≤ TT S.P ⊤ Q.s := by { unfold TT; positivity }
                                    positivity) q0
    have q1 : L * (Ha ^ 2 * W.s ^ 3 + W.s ^ (2 + 20 * S.P.σ)) ≤ L * (2 * (Ha ^ 2 * W.s ^ 3) + (Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ))) := mul_le_mul_of_nonneg_left (by have := sq_nonneg Q.s; linarith) hL
    have q3 : 0 ≤ L * C3 * (2 * (Ha ^ 2 * W.s ^ 3) + (Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ))) := by positivity
    have q4 : 0 ≤ K' * Z := by positivity
    have q5 : 0 ≤ L * C3 * RS S.P.B e e (gt S.P Q lam) W ∅ em := by positivity
    linarith
end FH.QG.SH
