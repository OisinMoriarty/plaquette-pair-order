/-
FH.W13_RegFam. The regularity clause `LabReg` is preserved by the five kinds of C.5.
-/
import FH.W13_Reads
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.W13
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ correctionJ newPotJ resJ sumJ trialJ triesJ insideJ
  earlier excludeJ intJ chooseJ particleJ clusterJ failedJ trueResJ dumResJ newFamJ)

variable {α : Type} [Fintype α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M 0} {L L' : Label M 0}
  {W : InnerJ α M} {P : PotJ α U} {f : FamJ α F} {H : LabelJ α L} {H' : LabelJ α L'}

theorem Jet.Coord.via {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {A : Ω → Jet α} (h : Jet.Coord A)
    {m : Ω' → Ω} (hm : Measurable m) {B : Ω' → Jet α} (e : ∀ x, B x = A (m x)) : Jet.Coord B := by
  have : B = fun x => A (m x) := funext e
  rw [this]; exact fun u => (h u).comp hm

theorem LabReg.choose {p : Prop} [d : Decidable p] (h : p → LabReg mG agree H) (h' : ¬p → LabReg mG agree H') :
    LabReg mG agree (chooseJ p H H') := by
  cases d with
  | isTrue hp => exact h hp
  | isFalse hp => exact h' hp

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀) (hk : OkC ok)
  (st : StartS mG ok agree c R₀ j U F) (hw : InReg agree W) (hp : PotReg mG agree P)
  (hf : ∀ a, LabReg mG agree (f.lab a))
local notation "R" => c.Rj R₀ j
include hM hc th hk st hw hp hf

theorem resJ_meas : Jet.Coord fun p : M.Cb × M.Hist × ML M => resJ W P f R (2^j) j p.1 p.2.1 p.2.2 :=
  (Jet.Coord.const 1).sub ((newPot_reg hM hc th st hw hp hf).on_measQ hM).neg.exp

theorem resJ_reads {b : M.Pt} {Q : M.Cb} (hQ : TC M b R Q) {p q : M.Hist × ML M}
    (h : Same M agree (M.B b (32*R)) p q) :
    resJ W P f R (2^j) j Q p.1 p.2 = resJ W P f R (2^j) j Q q.1 q.2 := by
  have r1 := FH.R6.Rj1 hc th.h1 j
  unfold resJ
  rw [(newPot_reg hM hc th st hw hp hf).on_reads (X := M.cells Q) (X' := M.B b (32*R)) (fun a ha z hz => ?_)
    (fun Y hY => FH.R6.Same.mono hM hY h)]
  obtain ⟨w, h1, h2⟩ := Finset.not_disjoint_iff.1 ha
  have d := FH.R6.dist_ball hM (show 0 ≤ 4 * R by linarith) h1 hz
  exact hM.bgeo.mono _ _ _ (by linarith) (hM.gx.col b _ _ w z (by linarith) (by linarith) (hQ.sub h2) d)

theorem part_reg (p : Particle F (2^j)) : LabReg mG agree (particleJ W P f R (2^j) c.c₀ p) := by
  have R0 := FH.R6.Rj0 hc th.h1 j
  cases p with
  | inl a => exact hf a
  | inr a =>
    have hE := FH.R6.CN.El.of hM hc th st a.1 a.2
    refine ⟨fun _ => True, ae_of_all _ fun _ => trivial,
      ⟨fun p => -correctionJ W P (f.lab a.1) R p.1.1 p.1.2, ?_, fun _ _ _ _ _ _ => rfl⟩, fun θ _ s _ p q hs => ?_⟩
    · exact Jet.Coord.neg (Jet.Coord.via (correction_meas hM hc th st hE hw hp (hf a.1)) measurable_fst fun _ => rfl)
    · exact congrArg Neg.neg (correction_reads hM hc th st hE hw hp (hf a.1)
        (FH.R6.Same.mono hM (hM.bgeo.mono _ _ _ (by linarith)) hs))

set_option maxHeartbeats 1000000 in
theorem clus_reg (cl : CIx F R (2^j)) : LabReg mG agree (clusterJ W P f R (2^j) c.c₀ cl) := by
  let p := cl.1.2
  let L := fun i => (p i).asLabel U F R (2^j) c.c₀
  have hP : ∀ i, Ok5 mG agree c.κ _ (L i) := fun i => FH.R6.CN.part_ok hM hc th hk st (p i)
  haveI := fun i => (hP i).prob
  have sub : ∀ i, (L i).S ⊆ (cluster U F R (2^j) c.c₀ cl).S := fun i => by
    refine subset_trans ?_ (Finset.subset_biUnion_of_mem (fun i => tS R (2^j) (cl.1.2 i).lab) (Finset.mem_univ i))
    show ((p i).asLabel U F R (2^j) c.c₀).S ⊆ tS R (2^j) (p i).lab
    rcases p i with a | a
    · show (F.lab a).S ⊆ tS R (2^j) (F.lab a)
      unfold tS; split
      · next e => exact FH.R6.CN.S32 hM hc th hk st e
      · exact Finset.Subset.refl _
    · show M.B (F.lab a.1).anchor (32*R) ⊆ tS R (2^j) (F.lab a.1)
      unfold tS; rw [if_pos a.2]
  have hr := fun i => part_reg hM hc th hk st hw hp hf (p i)
  unfold LabReg at hr
  choose gd g1 g2' g3 using hr
  choose h g2 using g2'
  refine ⟨fun θ => ∀ i, gd i (θ i), ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => (L i).π₀) i).ae (g1 i),
    ⟨fun q => Jet.base (cl.1.1.factorial:ℂ)⁻¹ * ∏ i, h i (q.1, (q.2.1 i, fun k => q.2.2 ⟨i,k⟩)), ?_, fun θ hθ s hs ω G => ?_⟩,
    fun θ hθ s hs q q' hq => ?_⟩
  · refine (Jet.Coord.const _).mul (Jet.Coord.prod _ fun i _ => ?_)
    refine Jet.Coord.via (g2 i).1 (measurable_fst.prodMk (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk ?_)) fun _ => rfl
    exact measurable_pi_lambda _ fun k => (measurable_pi_apply (⟨i,k⟩ : Σ i, (L i).nF)).comp (measurable_snd.comp measurable_snd)
  · exact congrArg (Jet.base (cl.1.1.factorial:ℂ)⁻¹ * ·) (Finset.prod_congr rfl fun i _ =>
      (g2 i).2 _ (hθ i) _ (fun k => hs ⟨i,k⟩) ω G)
  · exact congrArg (Jet.base (cl.1.1.factorial:ℂ)⁻¹ * ·) (Finset.prod_congr rfl fun i _ =>
      g3 i _ (hθ i) _ (fun k => hs ⟨i,k⟩) q q' (FH.R6.Same.mono hM (sub i) hq))

omit hf in
theorem failed_reg {a : F.ι} (ha : Elig (2^j) (F.lab a)) {K : LabelJ α (F.lab a)} (hK : LabReg mG agree K) :
    LabReg mG agree (failedJ R (2^j) K) := by
  have o := (st.lab a).1
  obtain ⟨gd,h1,⟨h,mh,eh⟩,h3⟩ := hK
  refine ⟨FH.R6.Gd (F.lab a) gd, FH.R6.Gd_ae o h1,
    ⟨fun q => h (q.1, q.2.1) * Jet.base ((M.fail 0 (q.2.2 ()) q.1.1 q.1.2 : ℝ):ℂ), ?_, fun θ hθ s hs ω G => ?_⟩, fun θ hθ s hs p q hq => ?_⟩
  · have m1 : Measurable fun q : (M.Hist × ML M) × (F.lab a).Θ × (Unit → Tr M (M.nT 0 R)) => (q.2.2 (), q.1) := ((measurable_pi_apply ()).comp (measurable_snd.comp measurable_snd)).prodMk measurable_fst
    have m2 := Complex.measurable_ofReal.comp ((FH.R6.failm hM (M.nT 0 R)).comp m1)
    exact (Jet.Coord.via mh (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) fun _ => rfl).mul (Jet.Coord.base m2)
  · change K.val ω G θ.1 θ.2 * _ = _
    rw [eh θ.1 hθ.1 θ.2 hθ.2]
    rfl
  · change K.val p.1 p.2 θ.1 θ.2 * Jet.base ((M.fail 0 (s ()) p.1 p.2 : ℝ):ℂ) = K.val q.1 q.2 θ.1 θ.2 * Jet.base ((M.fail 0 (s ()) q.1 q.2 : ℝ):ℂ)
    rw [h3 _ hθ.1 _ hθ.2 p q (FH.R6.Same.mono hM (FH.R6.CN.S32 hM hc th hk st ha) hq),
      FH.R6.CN.fail_reads hM hc th st (hs ()) hq]

theorem sumres_meas (n : ℕ) : Jet.Coord fun p : Tr M n × M.Hist × ML M => ∑ i,
    Jet.base ((M.I 0 (p.1.2 i) p.2.1 p.2.2 : ℂ) * earlier p.1 i p.2.1 p.2.2) * resJ W P f R (2^j) j (p.1.2 i) p.2.1 p.2.2 := by
  have mq : ∀ i, Measurable fun q : Tr M n × M.Hist × ML M => (q.1.2 i, q.2) := fun i => ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have a1 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => M.I 0 (p.1.2 i) p.2.1 p.2.2 := fun i => (FH.R6.Im hM).comp (mq i)
  refine Jet.Coord.sum _ fun i _ => Jet.Coord.mul (Jet.Coord.base (Measurable.mul ?_ ?_)) (Jet.Coord.via (resJ_meas hM hc th hk st hw hp hf) (mq i) fun _ => rfl)
  · exact Complex.measurable_ofReal.comp (a1 i)
  · unfold earlier
    exact Finset.measurable_prod _ fun l _ => Complex.measurable_ofReal.comp (measurable_const.sub (a1 l))

theorem trueRes_reg {a : F.ι} (ha : Elig (2^j) (F.lab a)) (e : ℝ) :
    LabReg mG agree (trueResJ W P f R (2^j) j e (f.lab a)) := by
  have o := (st.lab a).1
  haveI := o.prob
  have T := FH.R6.CN.tr_ok hM hc th st (F.lab a).anchor (M.nT 0 R)
  haveI := T.1
  obtain ⟨gd,h1,⟨h,mh,eh⟩,h3⟩ := hf a
  refine ⟨fun θ => gd θ.1 ∧ TCl (F.lab a).anchor R θ.2,
    (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae T.2),
    ⟨fun q => h (q.1, (q.2.1.1, q.2.2)) * ∑ i, Jet.base ((M.I 0 (q.2.1.2.2 i) q.1.1 q.1.2 : ℂ) * earlier q.2.1.2 i q.1.1 q.1.2) *
      resJ W P f R (2^j) j (q.2.1.2.2 i) q.1.1 q.1.2, ?_, fun θ hθ s hs ω G => ?_⟩, fun θ hθ s hs p q hq => ?_⟩
  · have m1 : Measurable fun q : (M.Hist × ML M) × ((F.lab a).Θ₀ × Tr M (M.nT 0 R)) × (F.lab a).Smp => (q.1, (q.2.1.1, q.2.2)) := measurable_fst.prodMk ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
    have m2 : Measurable fun q : (M.Hist × ML M) × ((F.lab a).Θ₀ × Tr M (M.nT 0 R)) × (F.lab a).Smp => (q.2.1.2, q.1) := (measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst
    exact (Jet.Coord.via mh m1 fun _ => rfl).mul (Jet.Coord.via (sumres_meas hM hc th hk st hw hp hf (M.nT 0 R)) m2 fun _ => rfl)
  · change (f.lab a).val ω G θ.1 s * _ = _
    rw [eh θ.1 hθ.1 s hs]
  · change (f.lab a).val p.1 p.2 θ.1 s * ∑ i, Jet.base ((M.I 0 (θ.2.2 i) p.1 p.2 : ℂ) * earlier θ.2 i p.1 p.2) * resJ W P f R (2^j) j (θ.2.2 i) p.1 p.2 =
      (f.lab a).val q.1 q.2 θ.1 s * ∑ i, Jet.base ((M.I 0 (θ.2.2 i) q.1 q.2 : ℂ) * earlier θ.2 i q.1 q.2) * resJ W P f R (2^j) j (θ.2.2 i) q.1 q.2
    rw [h3 _ hθ.1 _ hs p q (FH.R6.Same.mono hM (FH.R6.CN.S32 hM hc th hk st ha) hq)]
    have e1 : ∀ i, M.I 0 (θ.2.2 i) p.1 p.2 = M.I 0 (θ.2.2 i) q.1 q.2 := fun i => FH.R6.CN.I_reads hM hc th st (hθ.2 i) hq
    have e2 : ∀ i, resJ W P f R (2^j) j (θ.2.2 i) p.1 p.2 = resJ W P f R (2^j) j (θ.2.2 i) q.1 q.2 := fun i => resJ_reads hM hc th hk st hw hp hf (hθ.2 i) hq
    simp only [earlier, e1, e2]

theorem dumRes_reg {a : F.ι} (ha : Elig (2^j) (F.lab a)) (e : ℝ) :
    LabReg mG agree (dumResJ W P f R (2^j) j c.c₀ e (f.lab a)) := by
  have R0 := FH.R6.Rj0 hc th.h1 j
  have hE := FH.R6.CN.El.of hM hc th st a ha
  have T := FH.R6.CN.tr_ok hM hc th st (F.lab a).anchor (M.nT 0 R)
  have s4 : M.B (F.lab a).anchor (4*R) ⊆ M.B (F.lab a).anchor (32*R) := hM.bgeo.mono _ _ _ (by linarith)
  have mq : ∀ i, Measurable fun q : Tr M (M.nT 0 R) × M.Hist × ML M => (q.1.2 i, q.2) := fun i => ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have m2 : Measurable fun q : Tr M (M.nT 0 R) × M.Hist × ML M => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have ms : Jet.Coord fun p : Tr M (M.nT 0 R) × M.Hist × ML M =>
      -∑ i, trialJ W P (f.lab a) p.1 i p.2.1 ∅ * resJ W P f R (2^j) j (p.1.2 i) p.2.1 p.2.2 :=
    Jet.Coord.neg (Jet.Coord.sum _ fun i _ => Jet.Coord.mul (Jet.Coord.via (trial_meas hM hE.o hw hp (hf a) i ∅) m2 fun _ => rfl)
      (Jet.Coord.via (resJ_meas hM hc th hk st hw hp hf) (mq i) fun _ => rfl))
  refine ⟨TCl (F.lab a).anchor R, T.2,
    ⟨fun p => if M.has (M.B (F.lab a).anchor (4*R)) p.1.2 then 0 else
      -∑ i, trialJ W P (f.lab a) p.2.1 i p.1.1 ∅ * resJ W P f R (2^j) j (p.2.1.2 i) p.1.1 p.1.2, ?_, fun q hq s hs ω G => ?_⟩, fun q hq s hs p p' h => ?_⟩
  · refine Jet.Coord.ite ((measurable_snd.comp measurable_fst) (hM.mx.has _)) (Jet.Coord.const 0) ?_
    have m : Measurable fun p : (M.Hist × ML M) × Tr M (M.nT 0 R) × (dumRes U F R (2^j) j c.c₀ e (F.lab a)).Smp => (p.2.1, p.1) := (measurable_fst.comp measurable_snd).prodMk measurable_fst
    exact Jet.Coord.via ms m fun _ => rfl
  · change (if M.has (M.B (F.lab a).anchor (4*R)) G then 0 else _) = if M.has (M.B (F.lab a).anchor (4*R)) G then 0 else _
    split_ifs with h
    · rfl
    · refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
      rw [trial_reads hM hc th st hE hw hp (hf a) hq i (p := (ω,G)) (p' := (ω,∅)) (FH.R6.same_empty hM h)]
  · change (if M.has (M.B (F.lab a).anchor (4*R)) p.2 then 0 else _) = if M.has (M.B (F.lab a).anchor (4*R)) p'.2 then 0 else _
    have hs' := FH.R6.Same.mono hM s4 h
    by_cases h1 : M.has (M.B (F.lab a).anchor (4*R)) p.2
    · rw [if_pos h1, if_pos ((FH.R6.Same.has hs').1 h1)]
    · rw [if_neg h1, if_neg fun h' => h1 ((FH.R6.Same.has hs').2 h')]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
      rw [trial_reads hM hc th st hE hw hp (hf a) hq i hs', resJ_reads hM hc th hk st hw hp hf (hq i) h]

/-- **all new labels are regular** -/
theorem newFam_reg (e : ℝ) : ∀ a, LabReg mG agree ((newFamJ W P f R (2^j) j c.c₀ e).lab a) := by
  rintro (cl | a | ⟨k,a⟩)
  · exact clus_reg hM hc th hk st hw hp hf cl
  · exact hf a.1
  · exact LabReg.choose (fun _ => failed_reg hM hc th hk st hw hp a.2 (hf a.1)) fun _ =>
      LabReg.choose (fun _ => trueRes_reg hM hc th hk st hw hp hf a.2 e) fun _ => dumRes_reg hM hc th hk st hw hp hf a.2 e

#print axioms newFam_reg
end FH.W13
