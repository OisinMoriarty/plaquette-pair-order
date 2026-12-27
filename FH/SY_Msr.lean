/-
FH.SY_Msr: **reading and joint measurability of all functions of Part C, at every stage, WITHOUT the hypothesis (LC_j)** (Theorem C.11(b), last two sentences l. 1249, and the measurability used in C.11(c)). For the class `Mod6`: from measurable primitives and periods `≥ 200R_i` every function of the potential at the stages `k ≤ i+1`
reads its support, is zero with a marker in it, and is measurable in the history (`preM`). The bounds, which need (LC_j), play no role: `PotM`, `LabM` are the clauses of `PotOkC`, `Ok5` (FH.C_Stmt, FH.R5_Cls) without bound, holomorphy and reality. Proofs adapted from FH.R6_Sum, R6_N, R6_GA, R6_V, R6_Lab. No axioms, no `sorry`.
-/
import FH.R6_C10
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.SY.Ms
open FH.R5 (TC TCl Ok5 Gx Lx Mx meas_int meas_lint sfin_kernel)
open FH FH.C FH.PB FH.BR FH.B Classical
open FH.R6 (Th Mod6 rh4 Rj1 Rj0 Rj_ge Rj_ge0 Rj_mon Rj_succ' dist_ball Same.mono Same.has same_empty trLaw_ok Im failm NIh Gd meas_tsum conn_union un_meas I_reads)
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
/-- potentials of earlier stages: order, diameters, reading, zero with a marker in the support, measurable -/
def PotM (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (U : Pot M) : Prop := ∀ a, U.gen a < j ∧
  M.diam (U.sup a) ≤ 9 * c.Rj R₀ (U.gen a) ∧ (∀ p q y, Same M agree (U.sup a) p q → U.val a p.1 p.2 y = U.val a q.1 q.2 y) ∧
  (∀ ω G y, M.has (U.sup a) G → U.val a ω G y = 0) ∧ ∀ G y, Measurable fun ω => U.val a ω G y
/-- labels: reading and joint measurability -/
structure LabM (mG : MeasurableSpace (ML M)) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (L : Label M g) : Prop where
  conn : M.conn L.S
  prob : IsProbabilityMeasure L.π₀
  inside : ∀ θ, ∀ z ∈ L.marks θ, M.mcell z ∈ L.S
  tri : ∀ i, IsProbabilityMeasure (M.trLaw (L.x i) (L.r i) (M.nT g (L.r i))) ∧ ∀ᵐ t ∂M.trLaw (L.x i) (L.r i) (M.nT g (L.r i)), TCl (L.x i) (L.r i) t
  gd : ∃ gd : L.Θ₀ → Prop, (∀ᵐ θ ∂L.π₀, gd θ) ∧ (∀ y, ∃ h : (M.Hist × ML M) × L.Θ → ℂ, Measurable h ∧ ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G, L.f ω G θ s y = h ((ω, G), (θ, s))) ∧
    ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ p q y, Same M agree L.S p q → L.f p.1 p.2 θ s y = L.f q.1 q.2 θ s y
  mm : Measurable L.marks
theorem LabM.of5 {κ δ : ℝ} {L : Label M g} (h : Ok5 mG agree κ δ L) : LabM mG agree L := by
  obtain ⟨gd, h1, h2, h3⟩ := h.gd
  exact ⟨h.conn, h.prob, h.inside, h.tri, ⟨gd, h1, h2, fun θ hθ s hs => (h3 θ hθ s hs).1⟩, h.mm⟩
structure StM (mG : MeasurableSpace (ML M)) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (U : Pot M) (F : Fam M g) : Prop where
  per : 200 * c.Rj R₀ j ≤ M.per
  lab : ∀ a, LabM mG agree (F.lab a) ∧ C10 c R₀ j (F.lab a)
  pot : PotM agree c R₀ j U
structure ElM (mG : MeasurableSpace (ML M)) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (L : Label M g) : Prop where
  o : LabM mG agree L
  S : L.S ⊆ M.B L.anchor (c.Rj R₀ j / 20)
theorem on_reads (hp : PotM agree c R₀ j U) {X X' : Finset M.Cell} (hs : ∀ a, ¬ Disjoint (U.sup a) X → U.sup a ⊆ X') (hm : ∀ {Y : Finset M.Cell} {p q : M.Hist × ML M}, Y ⊆ X' → Same M agree X' p q → Same M agree Y p q)
    {p q : M.Hist × ML M} (h : Same M agree X' p q) (y : Fld) : U.on X y p.1 p.2 = U.on X y q.1 q.2 :=
  tsum_congr fun a => by
    split_ifs with h'
    · rfl
    · exact (hp a).2.2.1 p q y (hm (hs a h') h)
theorem val_marks {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₁ R₀ : ℝ} {j : ℕ} {U : Pot M}
    (hM : Mod6 M mG Ki ok g agree c C₅ R₁) (hp : PotM agree c R₀ j U) (a : U.ι) (ω : M.Hist) (G : ML M) (y : Fld) : U.val a ω G y = if M.has (U.sup a) G then 0 else U.val a ω ∅ y := by
  split_ifs with h
  · exact (hp a).2.2.2.1 ω G y h
  · exact (hp a).2.2.1 (ω, G) (ω, ∅) y (same_empty hM h)
theorem on_meas {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₁ R₀ : ℝ} {j : ℕ} {U : Pot M}
    (hM : Mod6 M mG Ki ok g agree c C₅ R₁) (hp : PotM agree c R₀ j U) (X : Finset M.Cell) (y : Fld) : Measurable fun p : M.Hist × ML M => U.on X y p.1 p.2 :=
  meas_tsum fun a => by
    by_cases h : Disjoint (U.sup a) X
    · simp only [if_pos h]; exact measurable_const
    · simp only [if_neg h]
      have e : (fun p : M.Hist × ML M => U.val a p.1 p.2 y) = fun p => if M.has (U.sup a) p.2 then 0 else U.val a p.1 ∅ y := funext fun p => val_marks hM hp a _ _ _
      rw [e]
      exact Measurable.ite (measurable_snd (hM.mx.has _)) measurable_const (((hp a).2.2.2.2 ∅ y).comp measurable_fst)
theorem on_measQ {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₁ R₀ : ℝ} {j : ℕ} {U : Pot M}
    (hM : Mod6 M mG Ki ok g agree c C₅ R₁) (hp : PotM agree c R₀ j U) (y : Fld) : Measurable fun p : M.Cb × M.Hist × ML M => U.on (M.cells p.1) y p.2.1 p.2.2 := by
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
  have m : Measurable fun p : (M.Hist × ML M) × Finset M.Cell => U.on p.2 y p.1.1 p.1.2 := measurable_from_prod_countable_left fun X => on_meas hM hp X y
  exact m.comp (measurable_snd.prodMk (mc.comp measurable_fst))
section num
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hp : PotM agree c R₀ j U) {L : Label M g} (hL : LabM mG agree L)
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
theorem NIm {h : (M.Hist × ML M) × L.Θ → ℂ} (mh : Measurable h) (y : Fld) {n : ℕ} (i : Fin n) :
    Measurable fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => NIh U L h y p.1.1.1 i p.1.2 p.2 := by
  have mq : ∀ l, Measurable fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => p.1.1.1.2 l := fun l => (measurable_pi_apply l).comp (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have mθ : Measurable fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => p.1.2 := measurable_snd.comp measurable_fst
  have mk : Measurable fun p : ((Tr M n × M.Ext) × L.Θ) × M.Hist => L.marks p.1.2.1 := hL.mm.comp (measurable_fst.comp mθ)
  refine (((((hM.ms.mwi y).comp ((mq i).prodMk measurable_snd))).mul (Complex.measurable_exp.comp ((on_measQ hM hp y).comp ((mq i).prodMk (measurable_snd.prodMk mk))))).mul
    (mh.comp ((measurable_snd.prodMk mk).prodMk mθ))).mul (Finset.measurable_prod _ fun l _ => ?_)
  exact Complex.measurable_ofReal.comp (measurable_const.sub ((Im hM).comp ((mq l).prodMk (measurable_snd.prodMk mk))))
theorem kerm (n : ℕ) (i : Fin n) : Measurable fun p : (Tr M n × M.Ext) × L.Θ => M.ker g (p.1.1.2 i) (L.marks p.2.1) p.1.2 := by
  have m : Measurable fun p : (Tr M n × M.Ext) × L.Θ => (p.1.1.2 i, L.marks p.2.1, p.1.2) :=
    ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk ((hL.mm.comp (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst))
  exact hM.mx.mker.comp m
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
theorem Nint_meas (y : Fld) {n : ℕ} (i : Fin n) : Measurable fun p : Tr M n × M.Ext => Nint U L y p.1 i p.2 := by
  obtain ⟨gd, h1, h2, -⟩ := hL.gd
  obtain ⟨h, mh, e⟩ := h2 y
  haveI := pi_prob hL
  simp only [Nint_eq hM hp hL h1 e]
  exact (StronglyMeasurable.integral_prod_right (f := fun (p : Tr M n × M.Ext) (θ : L.Θ) => ∫ ω, NIh U L h y p.1 i θ ω ∂M.ker g (p.1.2 i) (L.marks θ.1) p.2) (NIm2 hM hp hL mh y i).stronglyMeasurable).measurable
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
  have e3 := (h3 θ.1 hθ.1 θ.2 hθ.2) _ _ y (Same.mono hM hS sm)
  have e4 : ∀ l, M.I g (q.2 l) ω (L.marks θ.1) = M.I g (q.2 l) ω' (L.marks θ.1) := fun l => by unfold PM.I; rw [hM.loc (q.2 l) X _ _ (hq l) sm]
  dsimp only at e2 e3
  rw [e1, e2, e3]; simp only [e4]
end num
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) (st : StM mG agree c R₀ j U F)
include hM hc th st in
theorem El.of (a : F.ι) (ha : Elig (2 ^ j) (F.lab a)) : ElM mG agree c R₀ j (F.lab a) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (st.lab a).2
  have R0 := Rj0 hc th.h1 j
  refine ⟨(st.lab a).1, hM.geo.bary _ _ (st.lab a).1.conn (Rj_ge0 hc th.h1 j) st.per (h2.trans ?_)⟩
  have h6 : ((F.lab a).m : ℝ) / 2 ^ j ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; have : (F.lab a).m < 2 * 2 ^ j := ha
    exact_mod_cast this.le
  nlinarith
section
variable {L : Label M g} (hE : ElM mG agree c R₀ j L)
include hM hc th st in
theorem sup_in {Q : M.Cb} {b : M.Pt} (hQ : TC M b (c.Rj R₀ j) Q) (a : U.ι) (h : ¬ Disjoint (U.sup a) (M.cells Q)) : U.sup a ⊆ M.B b (4 * c.Rj R₀ j) := fun z hz => by
  obtain ⟨w, h1, h2⟩ := Finset.not_disjoint_iff.1 h
  have R0 := Rj0 hc th.h1 j
  have r1 := Rj0 hc th.h1 (U.gen a)
  have d1 : M.dist w z ≤ 2 * c.Rj R₀ j := by
    refine (dist_le_diam h1 hz).trans ((st.pot a).2.1.trans ?_)
    have h3 : c.ϱ * c.Rj R₀ (U.gen a) ≤ c.Rj R₀ j := by rw [← Rj_succ' hc th.h1]; exact Rj_mon hc th.h1 (st.pot a).1
    have := hc.r.1; nlinarith
  exact hM.bgeo.mono _ _ _ (by linarith) (hM.gx.col b _ _ w z (by linarith) (by linarith) (hQ.sub h2) d1)
open FH.R6 (cells_in S_in4) in
include hM hc th st hE in
theorem GAi_reads {n : ℕ} {q : Tr M n} (hq : TCl L.anchor (c.Rj R₀ j) q) (i : Fin n) {p p' : M.Hist × ML M} (hs : Same M agree (M.B L.anchor (4 * c.Rj R₀ j)) p p') (y : Fld) :
    GAi U L y q i p.1 p.2 = GAi U L y q i p'.1 p'.2 := by
  have e1 := hM.loc (q.2 i) _ _ _ (cells_in hM hc th (hq i)) hs
  have e2 := Nint_reads hM st.pot hE.o (S_in4 hM hc th hE.S) q i (fun l => cells_in hM hc th (hq l)) (fun z hz => by
    have h1 := ((hq i).deep z (hE.S hz)).2; have h2 := (hq i).s1; have h3 := Rj0 hc th.h1 j; linarith) (fun a h => sup_in hM hc th st (hq i) a h) hs y
  have e3 : Dint (g := g) U y (q.2 i) (M.ext (q.2 i) p.1 p.2) = Dint (g := g) U y (q.2 i) (M.ext (q.2 i) p'.1 p'.2) := by
    unfold Dint
    have mF : Measurable fun ω => M.wi (q.2 i) y ω * Complex.exp (U.on (M.cells (q.2 i)) y ω ∅) := by
      have m1 := (hM.ms.mwi y).comp (measurable_const (a := q.2 i) |>.prodMk (measurable_id (α := M.Hist)))
      have m2 := Complex.measurable_exp.comp ((on_measQ hM st.pot y).comp (measurable_const (a := q.2 i) |>.prodMk ((measurable_id (α := M.Hist)).prodMk (measurable_const (a := (∅ : ML M))))))
      exact m1.mul m2
    refine hM.lx.kloc (q.2 i) _ ∅ p p' (cells_in hM hc th (hq i)) (fun z hz => absurd hz (Finset.notMem_empty z)) hs _ mF fun ω ω' ha => ?_
    have sm : Same M agree (M.B L.anchor (4 * c.Rj R₀ j)) (ω, ∅) (ω', ∅) := ⟨ha, rfl⟩
    have h1 := hM.lx.wiloc (q.2 i) _ y ω ω' (cells_in hM hc th (hq i)) ha
    have h2 := on_reads st.pot (X := M.cells (q.2 i)) (fun a h => sup_in hM hc th st (hq i) a h) (fun h hs => Same.mono hM h hs) sm y
    dsimp only at h2
    rw [h1, h2]
  unfold GAi; dsimp only; rw [e1, e2, e3]
include hM st hE in
theorem GAi_meas (y : Fld) {n : ℕ} (i : Fin n) (G : ML M) : Measurable fun p : Tr M n × M.Hist => GAi U L y p.1 i p.2 G := by
  have mq : Measurable fun p : Tr M n × M.Hist => (p.1.2 i, p.2) := ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have me : Measurable fun p : Tr M n × M.Hist => M.ext (p.1.2 i) p.2 G := (hM.ms.mext G).comp mq
  unfold GAi; dsimp only
  refine Measurable.ite (mq (hM.mx.mI.preimage (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))) (((Nint_meas hM st.pot hE.o y i).comp (measurable_fst.prodMk me)).div ?_) measurable_const
  have md : Measurable fun p : M.Cb × M.Ext => Dint (g := g) U y p.1 p.2 := by
    unfold Dint
    refine meas_int (hM.mx.mker.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) (fun _ => hM.mx.kfin _ _ _) (f := fun (p : M.Cb × M.Ext) ω => M.wi p.1 y ω * Complex.exp (U.on (M.cells p.1) y ω ∅)) ?_
    have m2 : Measurable fun p : (M.Cb × M.Ext) × M.Hist => (p.1.1, p.2, (∅ : ML M)) := (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
    exact ((hM.ms.mwi y).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul (Complex.measurable_exp.comp ((on_measQ hM st.pot y).comp m2))
  exact md.comp (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk me)
include hM hc th st in
theorem tr_ok (b : M.Pt) (n : ℕ) : IsProbabilityMeasure (M.trLaw b (c.Rj R₀ j) n) ∧ ∀ᵐ t ∂M.trLaw b (c.Rj R₀ j) n, TCl b (c.Rj R₀ j) t := trLaw_ok hM b (Rj_ge0 hc th.h1 j) st.per n
include hM hc th st hE
theorem GA_reads {p p' : M.Hist × ML M} (hs : Same M agree (M.B L.anchor (4 * c.Rj R₀ j)) p p') (y : Fld) : GA U L (c.Rj R₀ j) y p.1 p.2 = GA U L (c.Rj R₀ j) y p'.1 p'.2 := by
  unfold GA excl
  have h := Same.has hs
  by_cases h1 : M.has (M.B L.anchor (4 * c.Rj R₀ j)) p.2
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg fun h' => h1 (h.2 h')]
    refine integral_congr_ae ((tr_ok hM hc th st _ _).2.mono fun q hq => ?_)
    exact Finset.sum_congr rfl fun i _ => GAi_reads hM hc th st hE hq i hs y
theorem GA_marks (ω : M.Hist) (G : ML M) (y : Fld) : GA U L (c.Rj R₀ j) y ω G = if M.has (M.B L.anchor (4 * c.Rj R₀ j)) G then 0 else GA U L (c.Rj R₀ j) y ω ∅ := by
  split_ifs with h
  · exact if_pos h
  · exact GA_reads hM hc th st hE (p := (ω, G)) (p' := (ω, ∅)) (same_empty hM h) y
theorem GAsum_meas (y : Fld) (n : ℕ) (G : ML M) : Measurable fun p : M.Hist × Tr M n => ∑ i, GAi U L y p.2 i p.1 G :=
  Finset.measurable_sum _ fun i _ => (GAi_meas hM st hE y i G).comp (measurable_snd.prodMk measurable_fst)
theorem GA_meas0 (y : Fld) (G : ML M) : Measurable fun ω => GA U L (c.Rj R₀ j) y ω G := by
  unfold GA excl; split_ifs with h
  · exact measurable_const
  · haveI := (tr_ok hM hc th st L.anchor (M.nT g (c.Rj R₀ j))).1
    exact (StronglyMeasurable.integral_prod_right (f := fun (ω : M.Hist) (q : Tr M (M.nT g (c.Rj R₀ j))) => ∑ i, GAi U L y q i ω G) (GAsum_meas hM hc th st hE y _ G).stronglyMeasurable).measurable
theorem GA_meas (y : Fld) : Measurable fun p : M.Hist × ML M => GA U L (c.Rj R₀ j) y p.1 p.2 := by
  have e : (fun p : M.Hist × ML M => GA U L (c.Rj R₀ j) y p.1 p.2) = fun p => if M.has (M.B L.anchor (4 * c.Rj R₀ j)) p.2 then 0 else GA U L (c.Rj R₀ j) y p.1 ∅ := funext fun p => GA_marks hM hc th st hE _ _ y
  rw [e]
  exact Measurable.ite (measurable_snd (hM.mx.has _)) measurable_const ((GA_meas0 hM hc th st hE y ∅).comp measurable_fst)
end
include hM hc th st
theorem Vok : PotM agree c R₀ (j + 1) (Vpot U F (c.Rj R₀ j) (2 ^ j) j) := fun a => by
  have hE := El.of hM hc th st a.1 a.2
  have r1 := Rj1 hc th.h1 j
  refine ⟨Nat.lt_succ_self j, ?_, fun p q y hs => GA_reads hM hc th st hE hs y, fun ω G y h => if_pos h, fun G y => GA_meas0 hM hc th st hE y G⟩
  exact (hM.bgeo.ball _ _ (by linarith)).trans (by show _ ≤ 9 * c.Rj R₀ j; linarith)
theorem new_pot : PotM agree c R₀ (j + 1) (U.add (Vpot U F (c.Rj R₀ j) (2 ^ j) j)) := by
  rintro (a | a)
  · obtain ⟨h1, h2⟩ := st.pot a; exact ⟨h1.trans (Nat.lt_succ_self _), h2⟩
  · exact Vok hM hc th st a
theorem res_reads {b : M.Pt} {Q : M.Cb} (hQ : TC M b (c.Rj R₀ j) Q) {p q : M.Hist × ML M} (h : Same M agree (M.B b (32 * c.Rj R₀ j)) p q) (y : Fld) :
    resF U F (c.Rj R₀ j) (2 ^ j) j Q y p.1 p.2 = resF U F (c.Rj R₀ j) (2 ^ j) j Q y q.1 q.2 := by
  have r1 := Rj1 hc th.h1 j
  unfold resF
  rw [on_reads (Vok hM hc th st) (X := M.cells Q) (X' := M.B b (32 * c.Rj R₀ j)) (fun a ha z hz => ?_) (fun h hs => Same.mono hM h hs) h y]
  obtain ⟨w, h1, h2⟩ := Finset.not_disjoint_iff.1 ha
  have d := dist_ball hM (show 0 ≤ 4 * c.Rj R₀ j by linarith) h1 hz
  exact hM.bgeo.mono _ _ _ (by linarith) (hM.gx.col b _ _ w z (by linarith) (by linarith) (hQ.sub h2) d)
theorem res_meas (y : Fld) : Measurable fun p : M.Cb × M.Hist × ML M => resF U F (c.Rj R₀ j) (2 ^ j) j p.1 y p.2.1 p.2.2 :=
  measurable_const.sub (Complex.measurable_exp.comp (on_measQ hM (Vok hM hc th st) y).neg)
end FH.SY.Ms
#print axioms FH.SY.Ms.res_reads
#print axioms FH.SY.Ms.GA_meas
