/-
FH.W13_Reads. Regularity of the probed objects at one stage: joint measurability and the region that is read, for
almost all auxiliary data as in `Ok5.gd`. Trials and corrections inherit both.
-/
import FH.W13_Coord
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.W13
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ correctionJ newPotJ resJ sumJ trialJ triesJ insideJ markedJ
  denJ innerNumJ numJ earlier excludeJ intJ)

variable {α : Type} [Fintype α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U V : Pot M} {F : Fam M 0} {L : Label M 0}
  {W : InnerJ α M} {P : PotJ α U} {P' : PotJ α V} {f : FamJ α F} {H : LabelJ α L}

structure InReg (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (W : InnerJ α M) : Prop where
  meas : Jet.Coord fun p : M.Cb × M.Hist => W.wi p.1 p.2
  reads : ∀ Q X ω ω', M.cells Q ⊆ X → agree X ω ω' → W.wi Q ω = W.wi Q ω'

structure PotReg (mG : MeasurableSpace (ML M)) (agree : Finset M.Cell → M.Hist → M.Hist → Prop)
    (P : PotJ α U) : Prop where
  meas : ∀ a, Jet.Coord fun p : M.Hist × ML M => P.val a p.1 p.2
  reads : ∀ a (p q : M.Hist × ML M), Same M agree (U.sup a) p q → P.val a p.1 p.2 = P.val a q.1 q.2

/-- jet form of the clause `gd` of `Ok5` -/
def LabReg (mG : MeasurableSpace (ML M)) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (H : LabelJ α L) : Prop :=
  ∃ gd : L.Θ₀ → Prop, (∀ᵐ θ ∂L.π₀, gd θ) ∧
    (∃ h : (M.Hist × ML M) × L.Θ → Jet α, Jet.Coord h ∧ ∀ θ, gd θ → ∀ s : L.Smp,
      (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G, H.val ω G θ s = h ((ω,G),(θ,s))) ∧
    ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) →
      ∀ p q : M.Hist × ML M, Same M agree L.S p q → H.val p.1 p.2 θ s = H.val q.1 q.2 θ s

theorem PotReg.zero : PotReg mG agree (PotJ.zero M : PotJ α _) := ⟨fun a => a.elim, fun a => a.elim⟩
theorem PotReg.add (h : PotReg mG agree P) (h' : PotReg mG agree P') : PotReg mG agree (P.add P') :=
  ⟨by rintro (a|a); exacts [h.meas a, h'.meas a], by rintro (a|a); exacts [h.reads a, h'.reads a]⟩

section
variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀)

include hM in
theorem PotReg.on_meas (h : PotReg mG agree P) (X : Finset M.Cell) :
    Jet.Coord fun p : M.Hist × ML M => P.on X p.1 p.2 := by
  refine Jet.Coord.tsum fun a => ?_
  by_cases hd : Disjoint (U.sup a) X
  · simp only [PotJ.read, if_pos hd]; exact Jet.Coord.const _
  · simp only [PotJ.read, if_neg hd]; exact h.meas a

include hM in
theorem PotReg.on_measQ (h : PotReg mG agree P) :
    Jet.Coord fun p : M.Cb × M.Hist × ML M => P.on (M.cells p.1) p.2.1 p.2.2 := by
  letI : MeasurableSpace (Finset M.Cell) := ⊤
  haveI : MeasurableSingletonClass (Finset M.Cell) := ⟨fun _ => trivial⟩
  have mc : Measurable M.cells := by
    refine measurable_to_countable' fun X => ?_
    have : M.cells ⁻¹' {X} = ⋂ z, {Q | z ∈ M.cells Q ↔ z ∈ X} := by ext Q; simp [Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun z => ?_
    by_cases hz : z ∈ X
    · simpa [hz] using hM.ms.mcells z
    · have e : {Q | z ∈ M.cells Q ↔ z ∈ X} = {Q | z ∈ M.cells Q}ᶜ := by ext Q; simp [hz]
      rw [e]; exact (hM.ms.mcells z).compl
  intro u
  have m : Measurable fun p : (M.Hist × ML M) × Finset M.Cell => P.on p.2 p.1.1 p.1.2 u :=
    measurable_from_prod_countable_left fun X => h.on_meas hM X u
  exact m.comp (measurable_snd.prodMk (mc.comp measurable_fst))

theorem PotReg.on_reads (h : PotReg mG agree P) {X X' : Finset M.Cell}
    (hs : ∀ a, ¬ Disjoint (U.sup a) X → U.sup a ⊆ X')
    {p q : M.Hist × ML M} (hm : ∀ Y ⊆ X', Same M agree Y p q) :
    P.on X p.1 p.2 = P.on X q.1 q.2 := by
  have : P.read X p.1 p.2 = P.read X q.1 q.2 := by
    funext a
    unfold PotJ.read
    split_ifs with hd
    · rfl
    · exact h.reads a p q (hm _ (hs a hd))
  unfold PotJ.on; rw [this]

include hM in
theorem inside_meas (hw : InReg agree W) (h : PotReg mG agree P) :
    Jet.Coord fun p : M.Cb × M.Hist × ML M => insideJ W P p.1 p.2.2 p.2.1 :=
  (hw.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul (h.on_measQ hM).exp

/-- the integrand of the numerator with the measurable representative `h` -/
def repJ (W : InnerJ α M) (P : PotJ α U) (L : Label M 0) (h : (M.Hist × ML M) × L.Θ → Jet α) {n : ℕ}
    (q : Tr M n) (i : Fin n) (θ : L.Θ) (ω : M.Hist) : Jet α :=
  insideJ W P (q.2 i) (L.marks θ.1) ω * h ((ω, L.marks θ.1), θ) * Jet.base (earlier q i ω (L.marks θ.1))

variable {δ : ℝ} (hL : Ok5 mG agree c.κ δ L)

include hM hL in
theorem rep_meas (hw : InReg agree W) (hp : PotReg mG agree P) {h : (M.Hist × ML M) × L.Θ → Jet α}
    (mh : Jet.Coord h) {n : ℕ} (i : Fin n) :
    Jet.Coord fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => repJ W P L h p.1.1.1 i p.1.2 p.2 := by
  have mq : ∀ l, Measurable fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => p.1.1.1.2 l := fun l => (measurable_pi_apply l).comp (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have mθ : Measurable fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => p.1.2 := measurable_snd.comp measurable_fst
  have mk : Measurable fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => L.marks p.1.2.1 := hL.mm.comp (measurable_fst.comp mθ)
  have m1 := (inside_meas hM hw hp).comp ((mq i).prodMk (measurable_snd.prodMk mk))
  have m2 := mh.comp ((measurable_snd.prodMk mk).prodMk mθ)
  refine (m1.mul m2).mul (Jet.Coord.base ?_)
  unfold earlier
  refine Finset.measurable_prod _ fun l _ => ?_
  exact Complex.measurable_ofReal.comp (measurable_const.sub ((FH.R6.Im hM).comp ((mq l).prodMk (measurable_snd.prodMk mk))))

include hM hL in
/-- the numerator in the trial list and the record -/
theorem numrep_meas (hw : InReg agree W) (hp : PotReg mG agree P) {h : (M.Hist × ML M) × L.Θ → Jet α}
    (mh : Jet.Coord h) {n : ℕ} (i : Fin n) :
    Jet.Coord fun p : Tr M n × M.Ext =>
      intJ L.π fun θ => intJ (M.ker 0 (p.1.2 i) (L.marks θ.1) p.2) (repJ W P L h p.1 i θ) := by
  haveI := FH.R6.pi_prob hL
  have m1 : Measurable fun p : (Tr M n × M.Ext) × L.Θ => (p.1.1.2 i, L.marks p.2.1, p.1.2) :=
    ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk ((hL.mm.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst))
  have mk : Measurable fun p : (Tr M n × M.Ext) × L.Θ => M.ker 0 (p.1.1.2 i) (L.marks p.2.1) p.1.2 := hM.mx.mker.comp m1
  have m := Jet.Coord.int mk (fun _ => hM.mx.kfin _ _ _)
    (F := fun (p : (Tr M n × M.Ext) × L.Θ) ω => repJ W P L h p.1.1 i p.2 ω) (rep_meas hM hL hw hp mh i)
  exact Jet.Coord.int (κ := fun _ : Tr M n × M.Ext => L.π) measurable_const (fun _ => inferInstance)
    (F := fun (p : Tr M n × M.Ext) θ => intJ (M.ker 0 (p.1.2 i) (L.marks θ.1) p.2) (repJ W P L h p.1 i θ)) m

include hL in
/-- good auxiliary data have full measure and give the representative -/
theorem marked_rep (hr : LabReg mG agree H) : ∃ (gd : L.Θ₀ → Prop) (h : (M.Hist × ML M) × L.Θ → Jet α),
    (∀ᵐ θ ∂L.π, FH.R6.Gd L gd θ) ∧ Jet.Coord h ∧
    (∀ θ, FH.R6.Gd L gd θ → ∀ ω G, H.val ω G θ.1 θ.2 = h ((ω,G),θ)) ∧
    (∀ θ, FH.R6.Gd L gd θ → ∀ p q : M.Hist × ML M, Same M agree L.S p q → H.val p.1 p.2 θ.1 θ.2 = H.val q.1 q.2 θ.1 θ.2) := by
  obtain ⟨gd,h1,⟨h,mh,e⟩,h3⟩ := hr
  exact ⟨gd,h,FH.R6.Gd_ae hL h1,mh,fun θ hθ => e θ.1 hθ.1 θ.2 hθ.2,fun θ hθ => h3 θ.1 hθ.1 θ.2 hθ.2⟩

theorem num_rep {gd : L.Θ₀ → Prop} {h : (M.Hist × ML M) × L.Θ → Jet α} (hg : ∀ᵐ θ ∂L.π, FH.R6.Gd L gd θ)
    (e : ∀ θ, FH.R6.Gd L gd θ → ∀ ω G, H.val ω G θ.1 θ.2 = h ((ω,G),θ)) {n : ℕ} (q : Tr M n) (i : Fin n) (x : M.Ext) :
    numJ W P H q i x = intJ L.π fun θ => intJ (M.ker 0 (q.2 i) (L.marks θ.1) x) (repJ W P L h q i θ) := by
  funext u
  refine integral_congr_ae (hg.mono fun θ hθ => ?_)
  dsimp only [innerNumJ]
  have : markedJ W P H q i θ = repJ W P L h q i θ := by
    funext ω; unfold markedJ repJ; rw [e θ hθ]
  rw [this]

variable (hc : c.Ok) (th : ThU c C₅ R₀) (st : StartS mG ok agree c R₀ j U F)
local notation "R" => c.Rj R₀ j

include hM hL in
theorem num_meas (hw : InReg agree W) (hp : PotReg mG agree P) (hr : LabReg mG agree H) {n : ℕ} (i : Fin n) :
    Jet.Coord fun p : Tr M n × M.Ext => numJ W P H p.1 i p.2 := by
  obtain ⟨gd,h,hg,mh,e,-⟩ := marked_rep hL hr
  simp only [num_rep hg e]
  exact numrep_meas hM hL hw hp mh i

include hM in
theorem den_meas (hw : InReg agree W) (hp : PotReg mG agree P) :
    Jet.Coord fun p : M.Cb × M.Ext => denJ W P p.1 p.2 := by
  have m1 : Measurable fun p : M.Cb × M.Ext => (p.1, (∅ : ML M), p.2) := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have mk : Measurable fun p : M.Cb × M.Ext => M.ker 0 p.1 ∅ p.2 := hM.mx.mker.comp m1
  have m2 : Measurable fun p : (M.Cb × M.Ext) × M.Hist => (p.1.1, p.2, (∅ : ML M)) := (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
  have m3 : Jet.Coord fun p : (M.Cb × M.Ext) × M.Hist => insideJ W P p.1.1 ∅ p.2 := fun u => by
    have h := (inside_meas hM hw hp u).comp m2
    simp only [Function.comp_def] at h
    exact h
  unfold denJ
  exact Jet.Coord.int mk (fun _ => hM.mx.kfin _ _ _) (F := fun (p : M.Cb × M.Ext) ω => insideJ W P p.1 ∅ ω) m3

include hM in
/-- locality of the kernel for jets -/
theorem kloc_jet {Q : M.Cb} {X : Finset M.Cell} {G : ML M} {p q : M.Hist × ML M} (h : M.cells Q ⊆ X)
    (hd : ∀ z ∈ G, 0 < M.depth Q (M.mcell z)) (hs : Same M agree X p q) {F : M.Hist → Jet α}
    (mF : Jet.Coord F) (hF : ∀ ω ω', agree X ω ω' → F ω = F ω') :
    intJ (M.ker 0 Q G (M.ext Q p.1 p.2)) F = intJ (M.ker 0 Q G (M.ext Q q.1 q.2)) F := by
  funext u
  exact hM.lx.kloc Q X G p q h hd hs (fun ω => F ω u) (mF u) fun ω ω' ha => congrFun (hF ω ω' ha) u

include hM hL in
/-- trials: measurable in the list and the history at fixed marks -/
theorem trial_meas (hw : InReg agree W) (hp : PotReg mG agree P) (hr : LabReg mG agree H) {n : ℕ} (i : Fin n) (G : ML M) :
    Jet.Coord fun p : Tr M n × M.Hist => trialJ W P H p.1 i p.2 G := by
  have mq : Measurable fun p : Tr M n × M.Hist => (p.1.2 i, p.2) := ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have me : Measurable fun p : Tr M n × M.Hist => M.ext (p.1.2 i) p.2 G := (hM.ms.mext G).comp mq
  unfold trialJ
  exact Jet.Coord.ratio (mq (hM.mx.mI.preimage (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))))
    ((num_meas hM hL hw hp hr i).comp (measurable_fst.prodMk me))
    ((den_meas hM hw hp).comp (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk me))

include hM hc th st in
theorem inside_reads (hw : InReg agree W) (hp : PotReg mG agree P) {Q : M.Cb} {b : M.Pt} (hQ : TC M b R Q) (G : ML M)
    {ω ω' : M.Hist} (h : agree (M.B b (4*R)) ω ω') : insideJ W P Q G ω = insideJ W P Q G ω' := by
  have sm : Same M agree (M.B b (4*R)) (ω,G) (ω',G) := ⟨h,rfl⟩
  unfold insideJ
  rw [hw.reads Q _ ω ω' (FH.R6.CN.cells_in hM hc th hQ) h,
    hp.on_reads (p := (ω,G)) (q := (ω',G)) (X := M.cells Q) (X' := M.B b (4*R))
      (fun a ha => FH.R6.CN.sup_in hM hc th st hQ a ha) (fun Y hY => FH.R6.Same.mono hM hY sm)]

variable (hE : FH.R6.CN.El mG ok agree c R₀ j L)

include hM hc th st hE in
set_option maxHeartbeats 1000000 in
/-- **a trial reads `B(a,4R)`** -/
theorem trial_reads (hw : InReg agree W) (hp : PotReg mG agree P) (hr : LabReg mG agree H) {n : ℕ} {q : Tr M n}
    (hq : TCl L.anchor R q) (i : Fin n) {p p' : M.Hist × ML M} (hs : Same M agree (M.B L.anchor (4*R)) p p') :
    trialJ W P H q i p.1 p.2 = trialJ W P H q i p'.1 p'.2 := by
  obtain ⟨gd,h,hg,mh,e,hrd⟩ := marked_rep hE.o hr
  have R1 := FH.R6.Rj0 hc th.h1 j
  have hcell := FH.R6.CN.cells_in hM hc th (hq i)
  have e1 := hM.loc (q.2 i) _ _ _ hcell hs
  have e2 : numJ W P H q i (M.ext (q.2 i) p.1 p.2) = numJ W P H q i (M.ext (q.2 i) p'.1 p'.2) := by
    rw [num_rep hg e, num_rep hg e]
    funext u
    refine integral_congr_ae (hg.mono fun θ hθ => ?_)
    refine congrFun (kloc_jet hM hcell (fun z hz => ?_) hs ?_ fun ω ω' ha => ?_) u
    · have h1 := ((hq i).deep _ (hE.S (hE.o.inside θ.1 z hz))).2; have h2 := (hq i).s1; linarith
    · have m0 : Measurable fun ω : M.Hist => (((q, M.ext (q.2 i) p.1 p.2), θ), ω) := measurable_const.prodMk measurable_id
      intro u
      have h := (rep_meas hM hE.o hw hp mh i u).comp m0
      simp only [Function.comp_def] at h
      exact h
    · have sm : Same M agree (M.B L.anchor (4*R)) (ω, L.marks θ.1) (ω', L.marks θ.1) := ⟨ha,rfl⟩
      have e4 : earlier q i ω (L.marks θ.1) = earlier q i ω' (L.marks θ.1) := by
        unfold earlier
        refine Finset.prod_congr rfl fun l _ => ?_
        have := hM.loc (q.2 l) _ _ _ (FH.R6.CN.cells_in hM hc th (hq l)) sm
        dsimp only at this
        unfold PM.I
        rw [this]
      have e5 := hrd θ hθ _ _ (FH.R6.Same.mono hM (FH.R6.CN.S_in4 hM hc th hE.S) sm)
      dsimp only at e5
      rw [e θ hθ, e θ hθ] at e5
      unfold repJ
      rw [inside_reads hM hc th st hw hp (hq i) _ ha, e4, e5]
  have e3 : denJ W P (q.2 i) (M.ext (q.2 i) p.1 p.2) = denJ W P (q.2 i) (M.ext (q.2 i) p'.1 p'.2) := by
    refine kloc_jet hM hcell (fun z hz => absurd hz (Finset.notMem_empty z)) hs ?_ fun ω ω' ha => ?_
    · have m0 : Measurable fun ω : M.Hist => (q.2 i, ω, (∅ : ML M)) := measurable_const.prodMk (measurable_id.prodMk measurable_const)
      intro u
      have h := (inside_meas hM hw hp u).comp m0
      simp only [Function.comp_def] at h
      exact h
    · exact inside_reads hM hc th st hw hp (hq i) _ ha
  unfold trialJ; dsimp only; rw [e1,e2,e3]

include hM hc th st hE in
theorem correction_reads (hw : InReg agree W) (hp : PotReg mG agree P) (hr : LabReg mG agree H)
    {p p' : M.Hist × ML M} (hs : Same M agree (M.B L.anchor (4*R)) p p') :
    correctionJ W P H R p.1 p.2 = correctionJ W P H R p'.1 p'.2 := by
  have h := FH.R6.Same.has hs
  unfold correctionJ excludeJ
  by_cases h1 : M.has (M.B L.anchor (4*R)) p.2
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg fun h' => h1 (h.2 h')]
    funext u
    refine integral_congr_ae ((FH.R6.CN.tr_ok hM hc th st _ _).2.mono fun q hq => ?_)
    refine congrFun (?_ : triesJ W P H p.1 p.2 q = triesJ W P H p'.1 p'.2 q) u
    exact Finset.sum_congr rfl fun i _ => trial_reads hM hc th st hE hw hp hr hq i hs

include hM hE in
theorem tries_meas (hw : InReg agree W) (hp : PotReg mG agree P) (hr : LabReg mG agree H) (n : ℕ) (G : ML M) :
    Jet.Coord fun p : M.Hist × Tr M n => triesJ W P H p.1 G p.2 :=
  Jet.Coord.sum _ fun i _ => (trial_meas hM hE.o hw hp hr i G).comp (measurable_snd.prodMk measurable_fst)

include hM hc th st hE in
theorem correction_meas (hw : InReg agree W) (hp : PotReg mG agree P) (hr : LabReg mG agree H) :
    Jet.Coord fun p : M.Hist × ML M => correctionJ W P H R p.1 p.2 := by
  have e : (fun p : M.Hist × ML M => correctionJ W P H R p.1 p.2) = fun p =>
      if M.has (M.B L.anchor (4*R)) p.2 then 0 else
        intJ (M.trLaw L.anchor R (M.nT 0 R)) (triesJ W P H p.1 ∅) := by
    funext p
    split_ifs with h
    · exact if_pos h
    · rw [correction_reads hM hc th st hE hw hp hr (p := p) (p' := (p.1,∅)) (FH.R6.same_empty hM h)]
      refine if_neg ?_
      rintro ⟨z,hz,-⟩; exact absurd hz (Finset.notMem_empty z)
  rw [e]
  haveI := (FH.R6.CN.tr_ok hM hc th st L.anchor (M.nT 0 R)).1
  exact Jet.Coord.ite (measurable_snd (hM.mx.has _)) (Jet.Coord.const 0)
    ((Jet.Coord.int (κ := fun _ : M.Hist => M.trLaw L.anchor R (M.nT 0 R)) measurable_const (fun _ => inferInstance)
      (F := fun ω q => triesJ W P H ω ∅ q) (tries_meas hM hE hw hp hr _ ∅)).comp measurable_fst)

include hM hc th st in
/-- the new potential is regular -/
theorem newPot_reg (hw : InReg agree W) (hp : PotReg mG agree P) (hf : ∀ a, LabReg mG agree (f.lab a)) :
    PotReg mG agree (newPotJ W P f R (2^j) j) :=
  ⟨fun a => correction_meas hM hc th st (FH.R6.CN.El.of hM hc th st a.1 a.2) hw hp (hf a.1),
   fun a p q h => correction_reads hM hc th st (FH.R6.CN.El.of hM hc th st a.1 a.2) hw hp (hf a.1) h⟩
end

#print axioms trial_meas
#print axioms trial_reads
#print axioms newPot_reg
end FH.W13
