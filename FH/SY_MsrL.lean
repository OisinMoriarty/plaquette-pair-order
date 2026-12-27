/-
FH.SY_MsrL: the new labels read and are measurable without (LC_j) (`new_labM`), and **all stages** (`preM`): for the class `Mod6`, primitives with Input C.0 and periods `≥ 200R_i`, every function of the potential at the stages `k ≤ i+1` reads its support, is zero with a marker in it and is measurable. No axioms, no `sorry`.
-/
import FH.SY_Msr
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.SY.Ms
open FH.R5 (TC TCl Ok5 Gx Lx Mx meas_int meas_lint sfin_kernel)
open FH FH.C FH.PB FH.BR FH.B Classical
open FH.R6 (Th Mod6 In5 rh4 Rj1 Rj0 Rj_ge Rj_ge0 Rj_mon Rj_succ' dist_ball Same.mono Same.has same_empty trLaw_ok Im failm NIh Gd meas_tsum conn_union un_meas cells_in thr)
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
attribute [local irreducible] FH.C.resF FH.C.GAi FH.C.GA
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) (st : StM mG agree c R₀ j U F)
include hM hc th st
local notation "RR" => c.Rj R₀ j
theorem S32 {a : F.ι} (ha : Elig (2 ^ j) (F.lab a)) : (F.lab a).S ⊆ M.B (F.lab a).anchor (32 * RR) :=
  (El.of hM hc th st a ha).S.trans (hM.bgeo.mono _ _ _ (by linarith [Rj0 hc th.h1 j]))
theorem conn32 (b : M.Pt) : M.conn (M.B b (32 * RR)) := hM.bconn _ _ (by linarith [Rj1 hc th.h1 j])
/-- a particle as a label -/
theorem part_ok (p : Particle F (2 ^ j)) : LabM mG agree (p.asLabel U F RR (2 ^ j) c.c₀) := by
  have R0 := Rj0 hc th.h1 j
  rcases p with a | a
  · exact (st.lab a).1
  · have hE := El.of hM hc th st a.1 a.2
    exact ⟨conn32 hM hc th st _, Measure.dirac.isProbabilityMeasure, fun _ z hz => absurd hz (Finset.notMem_empty z), fun i => i.elim,
      ⟨fun _ => True, ae_of_all _ fun _ => trivial, fun y => ⟨fun p => -GA U (F.lab a.1) RR y p.1.1 p.1.2, ((GA_meas hM hc th st hE y).comp measurable_fst).neg, fun _ _ _ _ _ _ => rfl⟩, fun θ _ s _ p q y hs =>
        congrArg Neg.neg (GA_reads hM hc th st hE (Same.mono hM (hM.bgeo.mono _ _ _ (by linarith)) hs) y)⟩, measurable_const⟩
set_option maxHeartbeats 2000000 in
/-- **kind 1** -/
theorem clus_ok (cl : CIx F RR (2 ^ j)) : LabM mG agree (cluster U F RR (2 ^ j) c.c₀ cl) := by
  obtain ⟨⟨n, p⟩, hn, hcon, hdj⟩ := cl
  let P : Fin n → Label M g := fun i => (p i).asLabel U F RR (2 ^ j) c.c₀
  have hP : ∀ i, LabM mG agree (P i) := fun i => part_ok hM hc th st (p i)
  have sub : ∀ i, (P i).S ⊆ tS RR (2 ^ j) (p i).lab := fun i => by
    show ((p i).asLabel U F RR (2 ^ j) c.c₀).S ⊆ _
    rcases p i with a | a
    · show (F.lab a).S ⊆ tS RR (2 ^ j) (F.lab a)
      unfold tS; split
      · next e => exact S32 hM hc th st e
      · exact Finset.Subset.refl _
    · show M.B (F.lab a.1).anchor (32 * RR) ⊆ tS RR (2 ^ j) (F.lab a.1)
      unfold tS; rw [if_pos a.2]
  have ct : ∀ i, M.conn (tS RR (2 ^ j) (p i).lab) := fun i => by
    unfold tS; split
    · exact conn32 hM hc th st _
    · rcases p i with a | a
      · exact (st.lab a).1.conn
      · exact (st.lab a.1).1.conn
  have sub' : ∀ i, (P i).S ⊆ Finset.univ.biUnion fun i => tS RR (2 ^ j) (p i).lab := fun i => (sub i).trans (Finset.subset_biUnion_of_mem (fun i => tS RR (2 ^ j) (p i).lab) (Finset.mem_univ i))
  haveI := fun i => (hP i).prob
  choose gd g1 g2 g3 using fun i => (hP i).gd
  refine ⟨conn_union (lt_of_lt_of_le two_pos hn) _ ct hcon, Measure.pi.instIsProbabilityMeasure _, ?_, fun a => (hP a.1).tri a.2,
    ⟨fun θ => ∀ i, gd i (θ i), ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => (P i).π₀) i).ae (g1 i), fun y => ?_, fun θ hθ s hs q q' y h => ?_⟩, ?_⟩
  · intro θ z hz
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hz
    exact sub' i ((hP i).inside _ z hi)
  · choose h mh eh using fun i => g2 i y
    refine ⟨fun q => ((n.factorial : ℂ)⁻¹) * ∏ i, h i (q.1, (q.2.1 i, fun k => q.2.2 ⟨i, k⟩)), ?_, fun θ hθ s hs ω G => ?_⟩
    · refine measurable_const.mul (Finset.measurable_prod _ fun i _ => (mh i).comp (measurable_fst.prodMk (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk ?_)))
      exact measurable_pi_lambda _ fun k => (measurable_pi_apply (⟨i, k⟩ : Σ i, (P i).nF)).comp (measurable_snd.comp measurable_snd)
    · show ((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f ω G (θ i) (fun k => s ⟨i, k⟩) y = _
      exact congrArg _ (Finset.prod_congr rfl fun i _ => eh i _ (hθ i) _ (fun k => hs ⟨i, k⟩) ω G)
  · show ((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f q.1 q.2 (θ i) (fun k => s ⟨i, k⟩) y = ((n.factorial : ℂ)⁻¹) * ∏ i, (P i).f q'.1 q'.2 (θ i) (fun k => s ⟨i, k⟩) y
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (g3 i _ (hθ i) _ fun k => hs ⟨i, k⟩) q q' y (Same.mono hM (sub' i) h))
  · show Measurable fun θ : ∀ i, (P i).Θ₀ => Finset.univ.biUnion fun i => (P i).marks (θ i)
    exact un_meas hM (fun i (θ : ∀ i, (P i).Θ₀) => (P i).marks (θ i)) fun i => (hP i).mm.comp (measurable_pi_apply i)
theorem I_reads {b : M.Pt} {Q : M.Cb} (hQ : TC M b RR Q) {p q : M.Hist × ML M} (h : Same M agree (M.B b (32 * RR)) p q) : M.I g Q p.1 p.2 = M.I g Q q.1 q.2 := by
  unfold PM.I
  rw [hM.loc Q (M.B b (32 * RR)) p q ((cells_in hM hc th hQ).trans (hM.bgeo.mono _ _ _ (by linarith [Rj0 hc th.h1 j]))) h]
theorem fail_reads {b : M.Pt} {n : ℕ} {q : Tr M n} (hq : TCl b RR q) {p p' : M.Hist × ML M} (h : Same M agree (M.B b (32 * RR)) p p') : M.fail g q p.1 p.2 = M.fail g q p'.1 p'.2 := by
  have : ∀ i, M.adm g (q.2 i) (M.ext (q.2 i) p.1 p.2) = M.adm g (q.2 i) (M.ext (q.2 i) p'.1 p'.2) := fun i =>
    hM.loc (q.2 i) (M.B b (32 * RR)) p p' ((cells_in hM hc th (hq i)).trans (hM.bgeo.mono _ _ _ (by linarith [Rj0 hc th.h1 j]))) h
  unfold PM.fail; simp only [this]
/-- **kind 3** -/
theorem fail_ok {a : F.ι} (ha : Elig (2 ^ j) (F.lab a)) : LabM mG agree (failed RR (2 ^ j) (F.lab a)) := by
  have R0 := Rj0 hc th.h1 j
  set L := F.lab a with hL
  have o : LabM mG agree L := (st.lab a).1
  obtain ⟨gd, h1, h2, h3⟩ := o.gd
  refine ⟨conn32 hM hc th st _, pi_prob o, fun θ z hz => S32 hM hc th st ha (o.inside _ z hz),
    fun _ => tr_ok hM hc th st _ _, ⟨Gd L gd, Gd_ae o h1, fun y => ?_, fun θ hθ s hs p q y h => ?_⟩, o.mm.comp measurable_fst⟩
  · obtain ⟨h, mh, eh⟩ := h2 y
    refine ⟨fun q => h (q.1, q.2.1) * ((M.fail g (q.2.2 ()) q.1.1 q.1.2 : ℝ) : ℂ), ?_, fun θ hθ s hs ω G => by show L.f ω G θ.1 θ.2 y * _ = _; rw [eh θ.1 hθ.1 θ.2 hθ.2]; rfl⟩
    refine (mh.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul (Complex.measurable_ofReal.comp ?_)
    have m : Measurable fun q : (M.Hist × ML M) × L.Θ × (Unit → Tr M (M.nT g RR)) => (q.2.2 (), q.1) := ((measurable_pi_apply ()).comp (measurable_snd.comp measurable_snd)).prodMk measurable_fst
    exact (failm hM (M.nT g RR)).comp m
  · show L.f p.1 p.2 θ.1 θ.2 y * _ = L.f q.1 q.2 θ.1 θ.2 y * _
    rw [(h3 _ hθ.1 _ hθ.2) p q y (Same.mono hM (S32 hM hc th st ha) h), fail_reads hM hc th st (hs ()) h]
theorem mr4 (y : Fld) (n : ℕ) : Measurable fun p : Tr M n × M.Hist × ML M => ∑ i, ((M.I g (p.1.2 i) p.2.1 p.2.2 : ℝ) : ℂ) * (∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (p.1.2 l) p.2.1 p.2.2 : ℝ) : ℂ)) * resF U F RR (2 ^ j) j (p.1.2 i) y p.2.1 p.2.2 := by
  have mq : ∀ i, Measurable fun q : Tr M n × M.Hist × ML M => (q.1.2 i, q.2) := fun i => ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have a1 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => M.I g (p.1.2 i) p.2.1 p.2.2 := fun i => (Im hM).comp (mq i)
  have a2 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => resF U F RR (2 ^ j) j (p.1.2 i) y p.2.1 p.2.2 := fun i => (res_meas hM hc th st y).comp (mq i)
  have a3 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => ((M.I g (p.1.2 i) p.2.1 p.2.2 : ℝ) : ℂ) := fun i => Complex.measurable_ofReal.comp (a1 i)
  have a4 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => ((1 - M.I g (p.1.2 i) p.2.1 p.2.2 : ℝ) : ℂ) := fun i => Complex.measurable_ofReal.comp (measurable_const.sub (a1 i))
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.mul (Measurable.mul (a3 i) ?_) (a2 i)
  exact Finset.measurable_prod _ fun l _ => a4 l
theorem mr5 {L : Label M g} (hE : ElM mG agree c R₀ j L) (y : Fld) (n : ℕ) : Measurable fun p : Tr M n × M.Hist × ML M => -∑ i, GAi U L y p.1 i p.2.1 ∅ * resF U F RR (2 ^ j) j (p.1.2 i) y p.2.1 p.2.2 := by
  have mq : ∀ i, Measurable fun q : Tr M n × M.Hist × ML M => (q.1.2 i, q.2) := fun i => ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have m2 : Measurable fun q : Tr M n × M.Hist × ML M => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have a1 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => GAi U L y p.1 i p.2.1 ∅ := fun i => (GAi_meas hM st hE y i ∅).comp m2
  have a2 : ∀ i, Measurable fun p : Tr M n × M.Hist × ML M => resF U F RR (2 ^ j) j (p.1.2 i) y p.2.1 p.2.2 := fun i => (res_meas hM hc th st y).comp (mq i)
  refine Measurable.neg (Finset.measurable_sum _ fun i _ => Measurable.mul (a1 i) (a2 i))
set_option maxHeartbeats 2000000 in
/-- **kind 4** -/
theorem tru_ok {a : F.ι} (ha : Elig (2 ^ j) (F.lab a)) : LabM mG agree (trueRes U F RR (2 ^ j) j (c.eps R₀ j) (F.lab a)) := by
  have R0 := Rj0 hc th.h1 j
  set L := F.lab a with hL
  have o : LabM mG agree L := (st.lab a).1
  obtain ⟨gd, h1, h2, h3⟩ := o.gd
  haveI := o.prob
  have T := tr_ok hM hc th st L.anchor (M.nT g RR)
  haveI := T.1
  refine ⟨conn32 hM hc th st _, inferInstanceAs (IsProbabilityMeasure (L.π₀.prod (M.trLaw L.anchor RR _))), fun θ z hz => S32 hM hc th st ha (o.inside _ z hz),
    o.tri, ⟨fun θ => gd θ.1 ∧ TCl L.anchor RR θ.2, (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae T.2), fun y => ?_, fun θ hθ s hs p q y h => ?_⟩, o.mm.comp measurable_fst⟩
  · obtain ⟨h, mh, eh⟩ := h2 y
    refine ⟨fun q => h (q.1, (q.2.1.1, q.2.2)) * ∑ i, ((M.I g (q.2.1.2.2 i) q.1.1 q.1.2 : ℝ) : ℂ) * (∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2.1.2.2 l) q.1.1 q.1.2 : ℝ) : ℂ)) * resF U F RR (2 ^ j) j (q.2.1.2.2 i) y q.1.1 q.1.2, ?_, fun θ hθ s hs ω G => by
      show L.f ω G θ.1 s y * _ = _; rw [eh θ.1 hθ.1 s hs]⟩
    have m1 : Measurable fun q : (M.Hist × ML M) × (L.Θ₀ × Tr M (M.nT g RR)) × L.Smp => (q.1, (q.2.1.1, q.2.2)) := measurable_fst.prodMk ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
    have m2 : Measurable fun q : (M.Hist × ML M) × (L.Θ₀ × Tr M (M.nT g RR)) × L.Smp => (q.2.1.2, q.1) := (measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst
    have h1' := mh.comp m1
    have h2' := (mr4 hM hc th st y (M.nT g RR)).comp m2
    refine Measurable.mul ?_ ?_
    · exact h1'
    · exact h2'
  · show L.f p.1 p.2 θ.1 s y * _ = L.f q.1 q.2 θ.1 s y * _
    rw [(h3 _ hθ.1 _ hs) p q y (Same.mono hM (S32 hM hc th st ha) h)]
    have e1 : ∀ i, M.I g (θ.2.2 i) p.1 p.2 = M.I g (θ.2.2 i) q.1 q.2 := fun i => I_reads hM hc th st (hθ.2 i) h
    have e2 : ∀ i, resF U F RR (2 ^ j) j (θ.2.2 i) y p.1 p.2 = resF U F RR (2 ^ j) j (θ.2.2 i) y q.1 q.2 := fun i => res_reads hM hc th st (hθ.2 i) h y
    simp only [e1, e2]
set_option maxHeartbeats 2000000 in
/-- **kind 5** -/
theorem dum_ok {a : F.ι} (ha : Elig (2 ^ j) (F.lab a)) : LabM mG agree (dumRes U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (F.lab a)) := by
  have R0 := Rj0 hc th.h1 j
  set L := F.lab a with hL
  have hE : ElM mG agree c R₀ j L := El.of hM hc th st a ha
  have T := tr_ok hM hc th st L.anchor (M.nT g RR)
  have s4 : M.B L.anchor (4 * RR) ⊆ M.B L.anchor (32 * RR) := hM.bgeo.mono _ _ _ (by linarith)
  refine ⟨conn32 hM hc th st _, T.1, fun θ z hz => absurd hz (Finset.notMem_empty z),
    fun i => i.elim, ⟨TCl L.anchor RR, T.2, fun y => ?_, fun q hq s hs p p' y h => ?_⟩, measurable_const⟩
  · refine ⟨fun p => if M.has (M.B L.anchor (4 * RR)) p.1.2 then 0 else -∑ i, GAi U L y p.2.1 i p.1.1 ∅ * resF U F RR (2 ^ j) j (p.2.1.2 i) y p.1.1 p.1.2, ?_, fun q hq s hs ω G => ?_⟩
    · refine Measurable.ite ((measurable_snd.comp measurable_fst) (hM.mx.has _)) measurable_const ?_
      have m : Measurable fun p : (M.Hist × ML M) × Tr M (M.nT g RR) × (dumRes U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) L).Smp => (p.2.1, p.1) := (measurable_fst.comp measurable_snd).prodMk measurable_fst
      have h' := (mr5 hM hc th st hE y (M.nT g RR)).comp m
      exact h'
    · show (if M.has (M.B L.anchor (4 * RR)) G then 0 else _) = if M.has (M.B L.anchor (4 * RR)) G then 0 else _
      split_ifs with h
      · rfl
      · refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
        rw [GAi_reads hM hc th st hE hq i (p := (ω, G)) (p' := (ω, ∅)) (same_empty hM h) y]
  · show (if M.has (M.B L.anchor (4 * RR)) p.2 then 0 else _) = if M.has (M.B L.anchor (4 * RR)) p'.2 then 0 else _
    have hs' := Same.mono hM s4 h
    by_cases h1 : M.has (M.B L.anchor (4 * RR)) p.2
    · rw [if_pos h1, if_pos ((Same.has hs').1 h1)]
    · rw [if_neg h1, if_neg fun h' => h1 ((Same.has hs').2 h')]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
      rw [GAi_reads hM hc th st hE hq i hs' y, res_reads hM hc th st (hq i) h y]
theorem new_labM : ∀ a, LabM mG agree ((newFam U F RR (2 ^ j) j c.c₀ (c.eps R₀ j)).lab a) := by
  rintro (cl | a | ⟨k, a⟩)
  · exact clus_ok hM hc th st cl
  · exact (st.lab a.1).1
  · show LabM mG agree (if k = 0 then failed RR (2 ^ j) (F.lab a.1) else if k = 1 then trueRes U F RR (2 ^ j) j (c.eps R₀ j) (F.lab a.1) else dumRes U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (F.lab a.1))
    split_ifs
    · exact fail_ok hM hc th st a.2
    · exact tru_ok hM hc th st a.2
    · exact dum_ok hM hc th st a.2
omit hM hc th st
/-- **all stages**, without (LC_k) -/
theorem preM (c : Cst) (C₅ Cr : ℝ) (hc : c.Ok) : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ →
    ∀ (P : PM) (mG : MeasurableSpace (ML P)) (Ki : P.Cb → P.Hist → ℕ) (g : ℝ) (agree) (F₀ : Fam P g) (ok : Finset P.Cell → ML P → Prop) (i : ℕ), Mod6 P mG Ki ok g agree c C₅ R₀ →
      In5 mG agree c (c.lam R₀ 0) Cr F₀ → 200 * c.Rj R₀ i ≤ P.per →
      ∀ k ≤ i + 1, (∀ a, LabM mG agree ((stage c R₀ F₀ k).2.lab a) ∧ C10 c R₀ k ((stage c R₀ F₀ k).2.lab a)) ∧ PotM agree c R₀ k (stage c R₀ F₀ k).1 := by
  obtain ⟨a3, h6⟩ := C_6g c hc
  obtain ⟨a5, -, h5⟩ := thr c C₅ hc
  refine ⟨max 1 (max a3 (max a5 (200 * Cr))), le_max_left _ _, fun R₀ hR P mG Ki g agree F₀ ok i hM hI hper k => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨r1, r3, r5, r6⟩ := hR
  have hϱ : 1 ≤ c.ϱ := by linarith [hc.r.1]
  have e0 : c.Rj R₀ 0 = R₀ := by simp [Cst.Rj]
  induction k with
  | zero =>
    intro _
    refine ⟨fun a => ⟨LabM.of5 (hI.ok a), ?_⟩, fun a => a.elim⟩
    have hs := hI.size a
    have m1 : (1 : ℝ) ≤ (F₀.lab a).m := by exact_mod_cast (hI.ok a).m1
    have d0 := diam_nonneg (F₀.lab a).S
    have c0 : (0 : ℝ) ≤ (F₀.lab a).S.card := Nat.cast_nonneg _
    haveI := hI.flag a
    show C10 c R₀ 0 (F₀.lab a)
    unfold C10; rw [e0]
    have hCr : Cr * (F₀.lab a).m ≤ 1 / 200 * R₀ * (F₀.lab a).m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hR3 : R₀ ≤ R₀ ^ 3 := by nlinarith [mul_self_nonneg (R₀ - 1)]
    refine ⟨(hI.ok a).m1, ?_, ?_, ?_, fun i => isEmptyElim i⟩
    · rw [pow_zero, div_one]; linarith
    · rw [pow_zero, div_one]; nlinarith
    · rw [show (F₀.lab a).fsum = 0 by unfold Label.fsum; simp]; positivity
  | succ k ih =>
    intro hk'
    have p := ih (by omega)
    have pk : 200 * c.Rj R₀ k ≤ P.per := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hper
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hϱ (by omega)) (by linarith)
    have st : StM mG agree c R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 := ⟨pk, p.1, p.2⟩
    have g6 := h6 R₀ r3 P g hM.bgeo.tri hM.bgeo.symm hM.bgeo.ball hM.geo.ball_card k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 (c.eps R₀ k) fun a => (p.1 a).2
    exact ⟨fun a => ⟨new_labM hM hc (h5 R₀ r5).1 st a, g6 a⟩, new_pot hM hc (h5 R₀ r5).1 st⟩
end FH.SY.Ms
#print axioms FH.SY.Ms.new_labM
#print axioms FH.SY.Ms.preM
