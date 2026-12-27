/-
FH.R6_GA: **the functions `G_A` of (C9)** for eligible labels: `|G_A| ≤ d_A`, holomorphic, real, zero with a marker in `B(a_A,4R)`, reads `B(a_A,4R)` only (l. 1062), measurable. Lemma C.8 for the class `Mod6` is complete with this file.
Copy of FH.R5_GA with the class `Mod6`. No axioms, no `sorry`.
-/
import FH.R6_G
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R6
open FH.R5
open FH FH.C FH.PB FH.BR FH.B Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
/-- what is known of an eligible label -/
structure El (mG : MeasurableSpace (ML M)) (ok : Finset M.Cell → ML M → Prop) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (L : Label M g) : Prop where
  o : Ok5 mG agree c.κ (c.del R₀ j) L
  S : L.S ⊆ M.B L.anchor (c.Rj R₀ j / 20)
  r : ∀ i, c.r₀ ≤ L.r i ∧ L.r i ≤ c.Rj R₀ j / c.K
  k : Lok ok L
variable (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) (hk : OkC ok) (st : Start5 mG ok agree c R₀ j U F)
include hM hc th st in
theorem El.of (a : F.ι) (ha : Elig (2 ^ j) (F.lab a)) : El mG ok agree c R₀ j (F.lab a) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (st.lab a).2
  have R0 := Rj0 hc th.h1 j
  refine ⟨(st.lab a).1, hM.geo.bary _ _ (st.lab a).1.conn (Rj_ge0 hc th.h1 j) st.per (h2.trans ?_), fun i => ⟨(h5 i).1, (h5 i).2.trans (div_le_div_of_nonneg_left R0.le (by linarith [hc.K1]) hc.r.2.1)⟩, st.okm a⟩
  have h6 : ((F.lab a).m : ℝ) / 2 ^ j ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; have : (F.lab a).m < 2 * 2 ^ j := ha
    exact_mod_cast this.le
  nlinarith
section
variable {L : Label M g} (hE : El mG ok agree c R₀ j L)
include hM hc th st in
/-- the supports of the old functions that meet a trial cube -/
theorem sup_in {Q : M.Cb} {b : M.Pt} (hQ : TC M b (c.Rj R₀ j) Q) (a : U.ι) (h : ¬ Disjoint (U.sup a) (M.cells Q)) : U.sup a ⊆ M.B b (4 * c.Rj R₀ j) := fun z hz => by
  obtain ⟨w, h1, h2⟩ := Finset.not_disjoint_iff.1 h
  have R0 := Rj0 hc th.h1 j
  have r1 := Rj0 hc th.h1 (U.gen a)
  have d1 : M.dist w z ≤ 2 * c.Rj R₀ j := by
    refine (dist_le_diam h1 hz).trans ((st.pot a).2.1.trans ?_)
    have h3 : c.ϱ * c.Rj R₀ (U.gen a) ≤ c.Rj R₀ j := by rw [← Rj_succ' hc th.h1]; exact Rj_mon hc th.h1 (st.pot a).1
    have := hc.r.1; nlinarith
  exact hM.bgeo.mono _ _ _ (by linarith) (hM.gx.col b _ _ w z (by linarith) (by linarith) (hQ.sub h2) d1)
include hM hc th in
theorem cells_in {Q : M.Cb} {b : M.Pt} (hQ : TC M b (c.Rj R₀ j) Q) : M.cells Q ⊆ M.B b (4 * c.Rj R₀ j) := hQ.sub.trans (hM.bgeo.mono _ _ _ (by linarith [Rj0 hc th.h1 j]))
include hM hc th in
theorem S_in4 {b : M.Pt} {S : Finset M.Cell} (h : S ⊆ M.B b (c.Rj R₀ j / 20)) : S ⊆ M.B b (4 * c.Rj R₀ j) := h.trans (hM.bgeo.mono _ _ _ (by linarith [Rj0 hc th.h1 j]))
include hM hc th in
theorem plainQ {Q : M.Cb} {b : M.Pt} (hQ : TC M b (c.Rj R₀ j) Q) {G : ML M} (h : ¬ M.has (M.B b (4 * c.Rj R₀ j)) G) (ω : M.Hist) : M.plain Q (M.ext Q ω G) :=
  hM.balg.plain Q ω G fun z hz => .inr fun h' => h ⟨z, hz, cells_in hM hc th hQ h'⟩
include hM hc th st hE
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
include hk in
/-- **(C16)** -/
theorem GAi_le {n : ℕ} {q : Tr M n} (hq : TCl L.anchor (c.Rj R₀ j) q) (i : Fin n) {ω : M.Hist} {G : ML M} (h : ¬ M.has (M.B L.anchor (4 * c.Rj R₀ j)) G) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) :
    ‖GAi U L y q i ω G‖ ≤ 3 * L.book c.c₀ := by
  unfold GAi; dsimp only; split_ifs with ha
  · exact (NDle hM hc th hk st hE.o hE.S hE.r hE.k (hq i) ha (plainQ hM hc th (hq i) h ω) hy).2
  · rw [norm_zero]; exact mul_nonneg (by norm_num) (mul_nonneg hE.o.A0 (Real.exp_pos _).le)
include hk in
theorem GAi_hol {n : ℕ} {q : Tr M n} (hq : TCl L.anchor (c.Rj R₀ j) q) (i : Fin n) {ω : M.Hist} {G : ML M} (h : ¬ M.has (M.B L.anchor (4 * c.Rj R₀ j)) G) :
    DifferentiableOn ℂ (fun y => GAi U L y q i ω G) (Metric.ball 0 (c.del R₀ (j + 1))) := by
  unfold GAi; dsimp only; split_ifs with ha
  · simp only [div_eq_mul_inv]
    refine (N_hol hM hc th hk st hE.o hE.S hE.k (hq i) ha (plainQ hM hc th (hq i) h ω)).mul (DifferentiableOn.fun_inv (D_hol hM hc th st (hq i) ha (plainQ hM hc th (hq i) h ω)) ?_)
    exact fun y hy => (NDle hM hc th hk st hE.o hE.S hE.r hE.k (hq i) ha (plainQ hM hc th (hq i) h ω) (mem_ball_zero_iff.1 hy).le).1
  · exact differentiableOn_const _
omit hc th in
theorem GAi_real {n : ℕ} (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) (y : Fin 4 → ℝ) : (GAi U L (fun i => (y i : ℂ)) q i ω G).im = 0 := by
  unfold GAi; dsimp only; split_ifs with ha
  · refine im_div (Nint_real hM st.pot hE.o q i _ y) (im_int (ae_of_all _ fun ω => ?_))
    exact im_mul (hM.balg.wreal _ _ _) (im_exp (on_real st.pot _ _ _ _))
  · rfl
omit hc th in
/-- measurable in the trial list and the history, for fixed markers -/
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
omit hE in
theorem tr_ok (b : M.Pt) (n : ℕ) : IsProbabilityMeasure (M.trLaw b (c.Rj R₀ j) n) ∧ ∀ᵐ t ∂M.trLaw b (c.Rj R₀ j) n, TCl b (c.Rj R₀ j) t := trLaw_ok hM b (Rj_ge0 hc th.h1 j) st.per n
/-- **`G_A` reads `B(a_A,4R)` only** -/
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
include hk in
theorem GA_le {ω : M.Hist} {G : ML M} {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) : ‖GA U L (c.Rj R₀ j) y ω G‖ ≤ dA (c.Rj R₀ j) c.c₀ L := by
  have b0 : 0 ≤ L.book c.c₀ := mul_nonneg hE.o.A0 (Real.exp_pos _).le
  have R0 := Rj0 hc th.h1 j
  unfold GA excl dA; split_ifs with h
  · rw [norm_zero]; positivity
  · haveI := (tr_ok hM hc th st L.anchor (M.nT g (c.Rj R₀ j))).1
    refine (norm_integral_le_of_norm_le_const (C := 6 * c.Rj R₀ j ^ 6 * L.book c.c₀) ((tr_ok hM hc th st _ _).2.mono fun q hq => ?_)).trans (by rw [Measure.real, measure_univ, ENNReal.toReal_one, mul_one])
    exact C_16_sum _ (fun i => GAi_le hM hc th hk st hE hq i h hy) b0 (hM.geo.nT g _ (Rj_ge0 hc th.h1 j))
theorem GAsum_meas (y : Fld) (n : ℕ) (G : ML M) : Measurable fun p : M.Hist × Tr M n => ∑ i, GAi U L y p.2 i p.1 G :=
  Finset.measurable_sum _ fun i _ => (GAi_meas hM st hE y i G).comp (measurable_snd.prodMk measurable_fst)
include hk in
theorem GA_hol (ω : M.Hist) (G : ML M) : DifferentiableOn ℂ (fun y => GA U L (c.Rj R₀ j) y ω G) (Metric.ball 0 (c.del R₀ (j + 1))) := by
  have b0 : 0 ≤ L.book c.c₀ := mul_nonneg hE.o.A0 (Real.exp_pos _).le
  unfold GA excl; split_ifs with h
  · exact differentiableOn_const _
  · haveI := (tr_ok hM hc th st L.anchor (M.nT g (c.Rj R₀ j))).1
    refine hol_int (b := fun _ => 6 * c.Rj R₀ j ^ 6 * L.book c.c₀) (fun y hy => ?_) ((tr_ok hM hc th st _ _).2.mono fun q hq => ?_) ((tr_ok hM hc th st _ _).2.mono fun q hq y hy => ?_) (integrable_const _)
    · exact ((GAsum_meas hM hc th st hE y _ G).comp ((measurable_const (a := ω)).prodMk measurable_id)).aestronglyMeasurable
    · exact DifferentiableOn.fun_sum fun i _ => GAi_hol hM hc th hk st hE hq i h
    · exact C_16_sum _ (fun i => GAi_le hM hc th hk st hE hq i h (mem_ball_zero_iff.1 hy).le) b0 (hM.geo.nT g _ (Rj_ge0 hc th.h1 j))
theorem GA_real (ω : M.Hist) (G : ML M) (y : Fin 4 → ℝ) : (GA U L (c.Rj R₀ j) (fun i => (y i : ℂ)) ω G).im = 0 := by
  unfold GA excl; split_ifs with h
  · rfl
  · exact im_int (ae_of_all _ fun q => im_sum _ _ fun i _ => GAi_real hM st hE q i ω G y)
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
end FH.R6
#print axioms FH.R6.GA_le
#print axioms FH.R6.GA_hol
#print axioms FH.R6.GA_reads
#print axioms FH.R6.GA_meas
