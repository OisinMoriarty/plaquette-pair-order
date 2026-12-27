/-
FH.R6_N: **the numerators `N_{A,i}` of (C8)** for the class `Mod6`: measurability in the trial list and the exterior record, `|N| ≤ (3/2) b_A D_0` (Lemma C.8), holomorphy, reality, reading. Copy of FH.R5_N with the class `Mod6`. No axioms, no `sorry`.
-/
import FH.R6_C8
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R6
open FH.R5
open FH FH.C FH.PB FH.BR FH.B Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
/-! ## indicators of the tests -/
section tests
theorem I01 (Q : M.Cb) (ω : M.Hist) (G : ML M) : M.I g Q ω G = 0 ∨ M.I g Q ω G = 1 := by unfold PM.I; split_ifs <;> simp
theorem fail01 {n : ℕ} (q : Tr M n) (ω : M.Hist) (G : ML M) : M.fail g q ω G = 0 ∨ M.fail g q ω G = 1 := by unfold PM.fail; split_ifs <;> simp
theorem ind01 (L : Label M g) (ω : M.Hist) (G : ML M) (s : L.Smp) : 0 ≤ L.ind ω G s ∧ L.ind ω G s ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg fun i _ => by rcases fail01 (g := g) (s i) ω G with h | h <;> rw [h] <;> norm_num
  · exact Finset.prod_le_one (fun i _ => by rcases fail01 (g := g) (s i) ω G with h | h <;> rw [h] <;> norm_num) fun i _ => by rcases fail01 (g := g) (s i) ω G with h | h <;> rw [h] <;> norm_num
theorem prodI (n : ℕ) (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) : ‖∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) ω G : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun l _ => ?_
  rw [Complex.norm_real]
  rcases I01 (g := g) (q.2 l) ω G with h | h <;> rw [h] <;> norm_num
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀)
include hM
theorem Im : Measurable fun p : M.Cb × M.Hist × ML M => M.I g p.1 p.2.1 p.2.2 := Measurable.ite hM.mx.mI measurable_const measurable_const
theorem failm (n : ℕ) : Measurable fun p : Tr M n × M.Hist × ML M => M.fail g p.1 p.2.1 p.2.2 := by
  refine Measurable.ite ?_ measurable_const measurable_const
  have e : {p : Tr M n × M.Hist × ML M | ∀ i, ¬ M.adm g (p.1.2 i) (M.ext (p.1.2 i) p.2.1 p.2.2)} = ⋂ i, {p | ¬ M.adm g (p.1.2 i) (M.ext (p.1.2 i) p.2.1 p.2.2)} := by ext p; simp
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.compl ?_
  have m : Measurable fun p : Tr M n × M.Hist × ML M => (p.1.2 i, p.2) := ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  exact m hM.mx.mI
/-- the samples of the flags are independent -/
theorem ind_int (L : Label M g) (h : ∀ i, IsProbabilityMeasure (M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)))) (ω : M.Hist) (G : ML M) :
    ∫⁻ s, er (L.ind ω G s) ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) = ∏ i, ∫⁻ t, er (M.fail g t ω G) ∂M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)) := by
  let A : ∀ i, Set (Tr M (M.nT g (L.r i))) := fun i => {t | ∀ k, ¬ M.adm g (t.2 k) (M.ext (t.2 k) ω G)}
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    have := (failm hM (M.nT g (L.r i))).comp ((measurable_id (α := Tr M (M.nT g (L.r i)))).prodMk (measurable_const (a := (ω, G))))
    have e : A i = (fun t => M.fail g t ω G) ⁻¹' {1} := by
      ext t; simp only [A, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, PM.fail]; split_ifs with h <;> simp [h]
    rw [e]; exact this (measurableSet_singleton _)
  have e1 : ∀ i, ∫⁻ t, er (M.fail g t ω G) ∂M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)) = M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)) (A i) := fun i => by
    rw [← lintegral_indicator_one (hA i)]
    refine lintegral_congr fun t => ?_
    by_cases h : t ∈ A i
    · rw [show M.fail g t ω G = 1 from if_pos h, Set.indicator_of_mem h]; simp [er]
    · rw [show M.fail g t ω G = 0 from if_neg h, Set.indicator_of_notMem h]; simp [er]
  have e2 : ∀ s : L.Smp, er (L.ind ω G s) = (Set.univ.pi A).indicator 1 s := fun s => by
    unfold Set.indicator Label.ind
    split_ifs with h
    · have : ∀ i, M.fail g (s i) ω G = 1 := fun i => if_pos (h i trivial)
      simp [this, er]
    · have : ∃ i, s i ∉ A i := by by_contra h'; push_neg at h'; exact h fun i _ => h' i
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]; simp [er]
  simp only [e1, e2]
  rw [lintegral_indicator_one (MeasurableSet.univ_pi hA), Measure.pi_pi]
theorem fail_int (a : M.Pt) (R : ℝ) (n : ℕ) (h : IsProbabilityMeasure (M.trLaw a R n)) (G : ML M) : Measurable fun ω => ∫⁻ t, er (M.fail g t ω G) ∂M.trLaw a R n := by
  have m : Measurable fun p : Tr M n × M.Hist => er (M.fail g p.1 p.2 G) := ((failm hM n).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).ennreal_ofReal
  exact m.lintegral_prod_left'
end tests

/-! ## the integrand -/
def NI (U : Pot M) (L : Label M g) (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n) (θ : L.Θ) (ω : M.Hist) : ℂ :=
  M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω (L.marks θ.1)) * L.f ω (L.marks θ.1) θ.1 θ.2 y * ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) ω (L.marks θ.1) : ℝ) : ℂ)
def NIh (U : Pot M) (L : Label M g) (h : (M.Hist × ML M) × L.Θ → ℂ) (y : Fld) {n : ℕ} (q : Tr M n) (i : Fin n) (θ : L.Θ) (ω : M.Hist) : ℂ :=
  M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω (L.marks θ.1)) * h ((ω, L.marks θ.1), θ) * ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) ω (L.marks θ.1) : ℝ) : ℂ)
/-- the good auxiliary variables of a label -/
def Gd (L : Label M g) (gd : L.Θ₀ → Prop) (θ : L.Θ) : Prop := gd θ.1 ∧ ∀ i, TCl (L.x i) (L.r i) (θ.2 i)
section num
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hp : PotOkC agree c R₀ j U) {L : Label M g} {δ : ℝ} (hL : Ok5 mG agree c.κ δ L)
include hL in
theorem Gd_ae {gd : L.Θ₀ → Prop} (h : ∀ᵐ θ ∂L.π₀, gd θ) : ∀ᵐ θ ∂L.π, Gd L gd θ := by
  haveI := hL.prob
  haveI := fun i => (hL.tri i).1
  have h1 : ∀ᵐ s ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))), ∀ i, TCl (L.x i) (L.r i) (s i) := ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval (fun i => M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) i).ae (hL.tri i).2
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h1)
include hL in
theorem pi_prob : IsProbabilityMeasure L.π := by
  haveI := hL.prob
  haveI := fun i => (hL.tri i).1
  unfold Label.π; infer_instance
include hM hp hL
/-- joint measurability of the integrand -/
theorem NIm {h : (M.Hist × ML M) × L.Θ → ℂ} (mh : Measurable h) (y : Fld) {n : ℕ} (i : Fin n) :
    Measurable fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => NIh U L h y p.1.1.1 i p.1.2 p.2 := by
  have mq : ∀ l, Measurable fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => p.1.1.1.2 l := fun l => (measurable_pi_apply l).comp (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have mθ : Measurable fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => p.1.2 := measurable_snd.comp measurable_fst
  have mk : Measurable fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => L.marks p.1.2.1 := hL.mm.comp (measurable_fst.comp mθ)
  refine (((((hM.ms.mwi y).comp ((mq i).prodMk measurable_snd))).mul (Complex.measurable_exp.comp ((on_measQ hM hp y).comp ((mq i).prodMk (measurable_snd.prodMk mk))))).mul
    (mh.comp ((measurable_snd.prodMk mk).prodMk mθ))).mul (Finset.measurable_prod _ fun l _ => ?_)
  exact Complex.measurable_ofReal.comp (measurable_const.sub ((Im hM).comp ((mq l).prodMk (measurable_snd.prodMk mk))))
/-- the kernels in the numerator -/
theorem kerm (n : ℕ) (i : Fin n) : Measurable fun p : (Tr M n × M.Ext) × L.Θ => M.ker g (p.1.1.2 i) (L.marks p.2.1) p.1.2 := by
  have m : Measurable fun p : (Tr M n × M.Ext) × L.Θ => (p.1.1.2 i, L.marks p.2.1, p.1.2) :=
    ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk ((hL.mm.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst))
  exact hM.mx.mker.comp m
/-- inner integral -/
theorem NIm2 {h : (M.Hist × ML M) × L.Θ → ℂ} (mh : Measurable h) (y : Fld) {n : ℕ} (i : Fin n) :
    Measurable fun p : (Tr M n × M.Ext) × L.Θ => ∫ ω, NIh U L h y p.1.1 i p.2 ω ∂M.ker g (p.1.1.2 i) (L.marks p.2.1) p.1.2 :=
  meas_int (kerm hM hp hL n i) (fun _ => hM.mx.kfin _ _ _) (NIm hM hp hL mh y i)
theorem Nint_eq {gd : L.Θ₀ → Prop} (hg : ∀ᵐ θ ∂L.π₀, gd θ) {h : (M.Hist × ML M) × L.Θ → ℂ} {y : Fld} (e : ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G, L.f ω G θ s y = h ((ω, G), (θ, s)))
    {n : ℕ} (q : Tr M n) (i : Fin n) (ex : M.Ext) : Nint U L y q i ex = ∫ θ, ∫ ω, NIh U L h y q i θ ω ∂M.ker g (q.2 i) (L.marks θ.1) ex ∂L.π := by
  unfold Nint
  refine integral_congr_ae ((Gd_ae hL hg).mono fun θ hθ => ?_)
  dsimp only
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  unfold NIh; rw [e θ.1 hθ.1 θ.2 hθ.2]
/-- **`N` is measurable in the trial list and the record** -/
theorem Nint_meas (y : Fld) {n : ℕ} (i : Fin n) : Measurable fun p : Tr M n × M.Ext => Nint U L y p.1 i p.2 := by
  obtain ⟨gd, h1, h2, -⟩ := hL.gd
  obtain ⟨h, mh, e⟩ := h2 y
  haveI := pi_prob hL
  simp only [Nint_eq hM hp hL h1 e]
  exact (StronglyMeasurable.integral_prod_right (f := fun (p : Tr M n × M.Ext) (θ : L.Θ) => ∫ ω, NIh U L h y p.1 i θ ω ∂M.ker g (p.1.2 i) (L.marks θ.1) p.2) (NIm2 hM hp hL mh y i).stronglyMeasurable).measurable
/-- **reading**: two histories that agree on `X`, which contains the cubes, the supports of the potential and the footprint, have the same `N` -/
theorem Nint_reads {X : Finset M.Cell} (hS : L.S ⊆ X) {n : ℕ} (q : Tr M n) (i : Fin n) (hq : ∀ l, M.cells (q.2 l) ⊆ X) (hd : ∀ z ∈ L.S, 0 < M.depth (q.2 i) z) (hU : ∀ a, ¬ Disjoint (U.sup a) (M.cells (q.2 i)) → U.sup a ⊆ X) {p p' : M.Hist × ML M}
    (hs : Same M agree X p p') (y : Fld) : Nint U L y q i (M.ext (q.2 i) p.1 p.2) = Nint U L y q i (M.ext (q.2 i) p'.1 p'.2) := by
  obtain ⟨gd, h1, h2, h3⟩ := hL.gd
  obtain ⟨h, mh, eh⟩ := h2 y
  unfold Nint
  refine integral_congr_ae ((Gd_ae hL h1).mono fun θ hθ => ?_)
  have mF : Measurable fun ω => M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω (L.marks θ.1)) * L.f ω (L.marks θ.1) θ.1 θ.2 y * ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) ω (L.marks θ.1) : ℝ) : ℂ) := by
    have m := (NIm hM hp hL mh y i).comp (measurable_const (a := ((q, M.ext (q.2 i) p.1 p.2), θ)) |>.prodMk (measurable_id (α := M.Hist)))
    refine (congrArg Measurable (funext fun ω => ?_)).mp m
    show NIh U L h y q i θ ω = _
    unfold NIh; rw [eh θ.1 hθ.1 θ.2 hθ.2]
  refine hM.lx.kloc (q.2 i) X (L.marks θ.1) p p' (hq i) (fun z hz => hd _ (hL.inside θ.1 z hz)) hs _ mF fun ω ω' ha => ?_
  have sm : Same M agree X (ω, L.marks θ.1) (ω', L.marks θ.1) := ⟨ha, rfl⟩
  have e1 := hM.lx.wiloc (q.2 i) X y ω ω' (hq i) ha
  have e2 := on_reads hp (X := M.cells (q.2 i)) hU (fun h hs => Same.mono hM h hs) sm y
  have e3 := (h3 θ.1 hθ.1 θ.2 hθ.2).1 _ _ y (Same.mono hM hS sm)
  have e4 : ∀ l, M.I g (q.2 l) ω (L.marks θ.1) = M.I g (q.2 l) ω' (L.marks θ.1) := fun l => by unfold PM.I; rw [hM.loc (q.2 l) X _ _ (hq l) sm]
  dsimp only at e2 e3
  rw [e1, e2, e3]; simp only [e4]
/-- **reality** -/
theorem Nint_real {n : ℕ} (q : Tr M n) (i : Fin n) (e : M.Ext) (y : Fin 4 → ℝ) : (Nint U L (fun i => (y i : ℂ)) q i e).im = 0 := by
  obtain ⟨gd, h1, h2, h3⟩ := hL.gd
  refine im_int ((Gd_ae hL h1).mono fun θ hθ => im_int (ae_of_all _ fun ω => ?_))
  exact im_mul (im_mul (im_mul (hM.balg.wreal _ _ _) (im_exp (on_real hp _ _ _ _))) ((h3 θ.1 hθ.1 θ.2 hθ.2).2.2.2 _ _ _)) (im_prod _ _ fun l _ => Complex.ofReal_im _)
end num
end FH.R6
#print axioms FH.R6.Nint_meas
#print axioms FH.R6.Nint_reads
#print axioms FH.R6.Nint_real
#print axioms FH.R6.ind_int
