/-
FH.W13L_Local. The one-label argument from primitive data: the load of the probed weight alone, the sum over one cell
of the old potential, and the regularity clauses. The numerator is replaced by a measurable representative that is
zero off a measurable set of good auxiliary data, so that its support clause holds everywhere.
(Copy of FH.W13_Local for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13_RegFam
import FH.W13L_Family
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ correctionJ newPotJ resJ sumJ trialJ triesJ insideJ markedJ
  denJ innerNumJ numJ earlier excludeJ intJ IntJ CubeReady ListReady TrialReady)
open FH.B86A (liftA)
open FH.W13.Slot (vacant)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ C : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M 0} {L : Label M 0}
  {W : InnerJ α M} {P : PotJ α U} {f : FamJ α F} {H : LabelJ α L}

/-- **The only analytic input on the probes at scale r.** On an admitted cube with a plain realized wall and legal
marks deep inside, the probed inner weight is a product of elementary factors with total mass `C(1+r³+K+k)`. -/
def Weights (C r : ℝ) (Ki : M.Cb → M.Hist → ℕ) (ok : Finset M.Cell → ML M → Prop) (W : InnerJ α M) : Prop :=
  ∀ (b : M.Pt) (Q : M.Cb), TC M b r Q → ∀ e, M.adm 0 Q e → M.plain Q e → Realized M Q e →
    ∀ G : ML M, ok (M.cells Q) G → (∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) →
      ∀ᵐ ω ∂M.ker 0 Q G e, Load C r (Ki Q ω) (M.kE G) 0 (W.wi Q ω)

theorem Load.mul_exp {r K k : ℝ} {A B : Jet α} {D : ℝ} (h : Load C r K k 0 A) (hr : 0 ≤ r) (hK : 0 ≤ K) (hk : 0 ≤ k)
    (hD : 0 ≤ D) (hB : B.nm ≤ D * r^3) : Load (C+D) r K k (B vacant) (A * FH.C86Z.expJ B) := by
  obtain ⟨m,X,V,rfl,h0,hx,ho,hv⟩ := h
  have t : 0 ≤ r^3 := by positivity
  have hs : 0 ≤ 1+r^3+K+k := by linarith
  have hd : D * r^3 ≤ D * (1+r^3+K+k) := mul_le_mul_of_nonneg_left (by linarith) hD
  have hd' : 0 ≤ D * (1+r^3+K+k) := mul_nonneg hD hs
  refine ⟨m,X,V+B,?_,?_,hx,?_,?_⟩
  · rw [Jet.exp_eq]; unfold Jet.bare; rw [Jet.exp_add, mul_assoc]
  · rw [Jet.add_cf, h0, zero_add]
  · rw [add_mul]; linarith
  · rw [Jet.part_add, add_mul]
    refine (Jet.nm_add _ _).trans ?_
    have := (Jet.nm_part B).trans hB
    linarith

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F) (hok : OkC ok)
  (hE : FH.R6.CN.El mG ok agree c R₀ j L)
local notation "R" => c.Rj R₀ j

include hM hc th in
/-- the load of the integrand -/
theorem weighted_of {b : M.Pt} {Q : M.Cb} (hQ : TC M b R Q) {e : M.Ext} {G : ML M} (hu : P.Proj 0)
    {S : ℝ} (h1 : S ≤ 1) (hS : Site P S)
    (h : ∀ᵐ ω ∂M.ker 0 Q G e, Load C R (Ki Q ω) (M.kE G) 0 (W.wi Q ω)) :
    Weighted (C + 8*c.Cv) R Ki W P Q e G := by
  have hR := (FH.R6.Rj0 hc th.h1 j).le
  have cv := hc.v
  refine h.mono fun ω hω => ?_
  have e1 : (P.on (M.cells Q) ω G) vacant = U.on (M.cells Q) 0 ω G := hu.on _ _ _
  unfold GoodWeight insideJ
  rw [← e1]
  refine hω.mul_exp hR (by positivity) (by positivity) (by linarith) ?_
  refine (hS.on _ ω G).1.trans ?_
  have hn : (0:ℝ) ≤ (M.cells Q).card := by positivity
  exact (mul_le_of_le_one_right hn h1).trans (FH.R6.CN.card_le hM hc hQ th.h1)

/-- everything known on one label and the old potential -/
structure Known (mG : MeasurableSpace (ML M)) (ok : Finset M.Cell → ML M → Prop)
    (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (Ki : M.Cb → M.Hist → ℕ) (c : Cst) (C r s : ℝ)
    (W : InnerJ α M) (P : PotJ α U) (H : LabelJ α L) : Prop where
  legal : Legal ok H
  bound : Bound c.κ (liftA s L).A H
  w0 : W.Proj 0
  p0 : P.Proj 0
  h0 : H.Proj 0
  wr : InReg agree W
  pr : PotReg mG agree P
  hr : LabReg mG agree H
  weight : Weights C r Ki ok W
  site : ∃ S ≤ 1, Site P S

variable {n : ℕ} {q : Tr M n} {i : Fin n} {ω : M.Hist} {G : ML M} {s : ℝ}

include hM hc th st hok hE in
set_option maxHeartbeats 2000000 in
/-- one admitted cube -/
theorem cube_total (hC : 1 ≤ C) (hs : 0 ≤ s) (k : Known mG ok agree Ki c C R s W P H)
    (hq : TCl L.anchor R q) (h : ¬ M.has (M.B L.anchor (4*R)) G)
    (ha : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G)) :
    CubeReady W P H q i (M.ext (q.2 i) ω G) ∧
      LocalTrial q i ω G (growth (C+8*c.Cv)) R c ok U Ki (liftA s L) (trialJ W P H q i ω G) := by
  let e := M.ext (q.2 i) ω G
  have cv := hc.v
  have hC' : 1 ≤ C + 8*c.Cv := by linarith
  have hp : M.plain (q.2 i) e := FH.R6.CN.plainQ hM hc th (hq i) h ω
  have he : Realized M (q.2 i) e := ⟨ω,G,rfl⟩
  have hR := (FH.R6.Rj0 hc th.h1 j).le
  obtain ⟨S,h1,hS⟩ := k.site
  haveI := FH.R6.pi_prob hE.o
  -- loads
  have w0 : Weighted (C+8*c.Cv) R Ki W P (q.2 i) e ∅ := weighted_of hM hc th (hq i) k.p0 h1 hS
    (k.weight _ _ (hq i) e ha hp he ∅ (hok.mono _ _ _ (Finset.empty_subset _) hok.empty) (by simp))
  have wm : ∀ᵐ θ ∂L.π₀, (∃ t ω G, H.val ω G θ t ≠ 0) → Weighted (C+8*c.Cv) R Ki W P (q.2 i) e (L.marks θ) :=
    ae_of_all _ fun θ ⟨t,ω',G',hn⟩ => weighted_of hM hc th (hq i) k.p0 h1 hS
      (k.weight _ _ (hq i) e ha hp he _
        (hok.mono _ _ _ (fun z hz => ((hq i).deep z (hE.S hz)).1) (k.legal _ _ _ _ hn).1)
        fun z hz => (hq i).deep _ (hE.S (hE.o.inside θ z hz)))
  have mb := Live.marked_estimate (q := q) (i := i) (e := e) hC' hR hE.o k.legal k.bound wm
  -- representative
  obtain ⟨gd,g,hg,mg,eg,-⟩ := marked_rep hE.o k.hr
  obtain ⟨T,hT,mT,nT⟩ := exists_measurable_superset_of_null (ae_iff.1 hg)
  let N : L.Θ → M.Hist → Jet α := fun θ ω => if θ ∈ T then 0 else repJ W P L g q i θ ω
  have tg : ∀ θ, θ ∉ T → FH.R6.Gd L gd θ := fun θ hθ => by
    by_contra hn; exact hθ (hT hn)
  have Nm : ∀ θ, θ ∉ T → N θ = markedJ W P H q i θ := fun θ hθ => by
    funext ω'; simp only [N, if_neg hθ]; unfold markedJ repJ; rw [eg θ (tg θ hθ)]
  have aeT : ∀ᵐ θ ∂L.π, θ ∉ T := measure_eq_zero_iff_ae_notMem.1 nT
  have aeN : ∀ᵐ θ ∂L.π, N θ = markedJ W P H q i θ := aeT.mono Nm
  have mN : Jet.Coord fun p : L.Θ × M.Hist => N p.1 p.2 := by
    refine Jet.Coord.ite (measurable_fst mT) (Jet.Coord.const 0) ?_
    have m0 : Measurable fun p : L.Θ × M.Hist => (((q, e), p.1), p.2) := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact Jet.Coord.via (rep_meas hM hE.o k.wr k.pr mg i) m0 fun _ => rfl
  have hn : ∀ᵐ θ ∂L.π₀, MarkedBound (growth (C+8*c.Cv)) R c ok U Ki (q.2 i) e (liftA s L) θ (fun t => N (θ,t)) := by
    refine mb.mono fun θ hθ => ⟨fun ⟨t,ω',hn⟩ => ?_, hθ.2.mono fun t ht => ht.mono fun ω' hω => ?_⟩
    · by_cases ht : (θ,t) ∈ T
      · exact absurd (by simp only [N, if_pos ht]) hn
      · refine hθ.1 ⟨t,ω',?_⟩
        change N (θ,t) ω' ≠ 0 at hn
        change markedJ W P H q i (θ,t) ω' ≠ 0
        rwa [← Nm _ ht]
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hω
      by_cases ht : (θ,t) ∈ T
      · simp only [N, if_pos ht, Jet.nm_zero]; exact Jet.nm_nn _
      · change (N (θ,t) ω').nm ≤ (markedJ W P H q i (θ,t) ω').nm
        rw [Nm _ ht]
  have md : Jet.Coord (insideJ W P (q.2 i) ∅) := by
    have m0 : Measurable fun ω : M.Hist => (q.2 i, ω, (∅ : ML M)) := measurable_const.prodMk (measurable_id.prodMk measurable_const)
    exact Jet.Coord.via (inside_meas hM k.wr k.pr) m0 fun _ => rfl
  have den : ∀ᵐ ω ∂M.ker 0 (q.2 i) ∅ e,
      insideJ W P (q.2 i) ∅ ω vacant = ((Real.exp (U.on (M.cells (q.2 i)) 0 ω ∅).re : ℝ) : ℂ) := by
    refine w0.mono fun ω hω => ?_
    rw [Load.const hω,Complex.ofReal_exp]
    have hz := FH.R6.on_real st.pot (M.cells (q.2 i)) ω ∅ 0
    simp only [Pi.zero_apply, Complex.ofReal_zero] at hz
    exact congrArg Complex.exp (Complex.ext rfl hz)
  have hd : ∀ᵐ ω ∂M.ker 0 (q.2 i) ∅ e, er (insideJ W P (q.2 i) ∅ ω).nm ≤
      FH.R6.E0 U (q.2 i) ∅ ω * er (growth (C+8*c.Cv) * (1+R^3+Ki (q.2 i) ω)^4) := by
    refine w0.mono fun ω hω => ?_
    simpa only [hM.balg.k0,Nat.cast_zero,add_zero] using hω.er hC' hR
  let D : LocalData α (growth (C+8*c.Cv)) R c ok U Ki (q.2 i) e (liftA s L) := ⟨_,N,md,mN,den,hd,hn⟩
  have hmt : Match q i D := by
    refine aeN.mono fun θ hθ => ae_of_all _ fun ω' => ?_
    change N θ ω' vacant = _
    rw [hθ]
    change Jet.zeroProbe (markedJ W P H q i θ ω') = FH.R6.NI U L 0 q i θ ω'
    rw [markedJ,map_mul,map_mul,FH.C86Z.proj_inside k.w0 k.p0,k.h0,Jet.zeroProbe_base]
    rfl
  obtain ⟨di,_,dn,_⟩ := denom_total hM hc th st (hq i) ha hp he hok (growth_nn _) md den hd
  have hL := allowance_el hE hs
  obtain ⟨hi,ho,_⟩ := num_total hM hc th st (hq i) ha hp he hok hL.o hL.S hL.r (growth_nn _) mN hn
  have inn : ∀ᵐ θ ∂L.π, intJ (M.ker 0 (q.2 i) (L.marks θ.1) e) (N θ) = innerNumJ W P H q i e θ :=
    aeN.mono fun θ hθ => by rw [hθ]; rfl
  have num : intJ L.π (fun θ => intJ (M.ker 0 (q.2 i) (L.marks θ.1) e) (N θ)) = numJ W P H q i e := by
    funext u
    exact integral_congr_ae (inn.mono fun θ hθ => congrFun hθ u)
  refine ⟨⟨di,(aeN.and hi).mono fun θ hθ => by rw [← hθ.1]; exact hθ.2,
    fun u => (ho u).congr (inn.mono fun θ hθ => congrFun hθ u),dn⟩,?_⟩
  unfold LocalTrial
  dsimp only
  rw [if_pos ha]
  refine ⟨D,hmt,?_⟩
  unfold trialJ FH.C86Z.ratioJ LocalData.jet
  dsimp only
  rw [if_pos ha,Jet.inv_eq (A:=denJ W P (q.2 i) e) dn, ← num]
  rfl

include hM hc th st hok hE in
set_option maxHeartbeats 1000000 in
/-- **the one-label estimate from primitive data** -/
theorem label_known {D : ℕ} (hC : 1 ≤ C) (hs : 0 ≤ s) (hB : absorb c (growth (C+8*c.Cv)) ≤ R₀) (hD : 67 ≤ D)
    (k : Known mG ok agree Ki c C R s W P H) : LabelOutput R c.c₀ s D W P H := by
  have hr := FH.R6.Rj_ge0 hc th.h1 j
  have hR := (FH.R6.Rj0 hc th.h1 j).le
  obtain ⟨pt,ht⟩ := FH.R6.CN.tr_ok hM hc th st L.anchor (M.nT 0 R)
  have hE' := allowance_el hE hs
  have b : 0 ≤ (liftA s L).book c.c₀ := mul_nonneg k.bound.1 (Real.exp_pos _).le
  have hn := hM.geo.nT 0 _ hr
  let B' := growth (C+8*c.Cv)
  have hp : 0 ≤ capRatio c B' R := cap_nn _ _ _
  have ab : ∀ q : Tr M (M.nT 0 R), TCl L.anchor R q → ∀ ω G, ¬ M.has (M.B L.anchor (4*R)) G →
      ∑ i, (trialJ W P H q i ω G).nm ≤ R^D * (liftA s L).book c.c₀ := by
    intro q hq ω G he
    have each (i : Fin (M.nT 0 R)) : (trialJ W P H q i ω G).nm ≤ capRatio c B' R * (liftA s L).book c.c₀ := by
      by_cases ha : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G)
      · have h := (cube_total hM hc th st hok hE hC hs k hq he ha).2
        unfold LocalTrial at h
        dsimp only at h
        rw [if_pos ha] at h
        obtain ⟨T,hm,eq⟩ := h
        rw [eq]
        exact (ratio_at_trial hM hc th st hok hE' (growth_nn _) hq he ha T hm).2
      · have : trialJ W P H q i ω G = 0 := by simp [trialJ,FH.C86Z.ratioJ,ha]
        rw [this,Jet.nm_zero]; exact mul_nonneg hp b
    refine (Finset.sum_le_sum (fun i _ => each i)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hn hp).trans
      (cap_power c (growth_nn _) (th.h1.trans hr) (hB.trans hr) hD)) b
  have bn : 0 ≤ R^D * (liftA s L).book c.c₀ := mul_nonneg (pow_nonneg hR _) b
  have hb (ω : M.Hist) (G : ML M) (he : ¬ M.has (M.B L.anchor (4*R)) G) :
      IntJ (M.trLaw L.anchor R (M.nT 0 R)) (triesJ W P H ω G) ∧
      (intJ (M.trLaw L.anchor R (M.nT 0 R)) (triesJ W P H ω G)).nm ≤ R^D * (liftA s L).book c.c₀ := by
    refine Jet.expect ?_ bn (ht.mono fun q hq => (Jet.nm_sum _ _).trans (ab q hq ω G he))
    have m0 : Measurable fun q : Tr M (M.nT 0 R) => (ω,q) := measurable_const.prodMk measurable_id
    exact Jet.Coord.via (tries_meas hM hE k.wr k.pr k.hr _ G) m0 fun _ => rfl
  refine ⟨⟨ht.mono fun q hq i ω G he ha => (cube_total hM hc th st hok hE hC hs k hq he ha).1,
    fun ω G he => (hb ω G he).1⟩,?_,ht.mono fun q hq => ab q hq⟩
  intro ω G
  unfold correctionJ excludeJ
  split_ifs with he
  · rwa [Jet.nm_zero]
  · exact (hb ω G he).2

#print axioms cube_total
#print axioms label_known
end FH.W13.L
