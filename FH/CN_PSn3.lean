/-
FH.CN_PSn3: copy of the THEOREMS of FH.PF_Sn3 for the corrected local condition `LCrS` (class `StartS`, FH.CN_Sep); the definitions are those of FH.PF_Sn3. No axioms, no `sorry`.
-/
import FH.PF_Sn3
import FH.CN_PSng
import FH.CN_C10
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF.CN
open FH.C FH.PB FH.R5  FH.BR Classical
open FH.R6 hiding B1 C14 C40 C_10_6 Cv48 D0pos D0top D_hol D_ratio Dl Dl0 Dwt E0_le E0m E19 E19_le E19_le' E19_pos El GA_hol GA_le GA_marks GA_meas GA_meas0 GA_reads GA_real GAi_hol GAi_le GAi_meas GAi_reads GAi_real GAsum_meas I_reads KKtop Km NDle NI_le N_hol N_inner N_le Pre5 R50 S32 S_in4 V17 Vok Von al al0 book0 c19 c20 cV cV_ok card_le cells_in clus_ok clus_val conn32 conn_union dp dp0 dp_inr dum_ok e13 el_near elig_near eps0 expo fail_ok fail_reads gPow_ok' gp half hol_prod intK kE_union lam0 lamW lam_eq lam_succ lam_tail lam_up log2 mr4 mr5 near_sum new_B new_lab new_ok nums ofR_mul ofR_mul3 on_le part_ok plainQ pre6 res_hol res_le res_meas res_reads res_real s1Q side3 single_le sup_in tS_card tS_ne thr tr_ok tru_ok tt0 u_le un_meas wt wt_norm wum ze ze0
open FH.R6.CN
/-! ## the bookkeeping of integrals -/
theorem absT {A T Ω : Type*} [MeasurableSpace A] [MeasurableSpace T] [MeasurableSpace Ω] {N : ℕ} (π : Measure A) (ν : Measure T) [IsProbabilityMeasure π] [IsProbabilityMeasure ν] (m : A → Measure Ω)
    (f0 : A → Ω → ℂ) (f3 f4 : A × T → Ω → ℂ) (fX : Fin N → A × T → Ω → ℂ)
    (i3 : (∀ᵐ p ∂π.prod ν, Integrable (f3 p) (m p.1)) ∧ Integrable (fun p => ∫ ω, f3 p ω ∂m p.1) (π.prod ν)) (i4 : (∀ᵐ p ∂π.prod ν, Integrable (f4 p) (m p.1)) ∧ Integrable (fun p => ∫ ω, f4 p ω ∂m p.1) (π.prod ν))
    (iX : ∀ i, (∀ᵐ p ∂π.prod ν, Integrable (fX i p) (m p.1)) ∧ Integrable (fun p => ∫ ω, fX i p ω ∂m p.1) (π.prod ν))
    (e : ∀ p ω, f0 p.1 ω = f3 p ω + f4 p ω + ∑ i, fX i p ω) (C : Fin N → T → ℂ) (h : ∀ᵐ q ∂ν, ∀ i, ∫ θ, ∫ ω, fX i (θ, q) ω ∂m θ ∂π = C i q) :
    ∫ θ, ∫ ω, f0 θ ω ∂m θ ∂π = ∫ p, ∫ ω, f3 p ω ∂m p.1 ∂π.prod ν + ∫ p, ∫ ω, f4 p ω ∂m p.1 ∂π.prod ν + ∑ i, ∫ q, C i q ∂ν := by
  have key : ∀ᵐ p ∂π.prod ν, ∫ ω, f0 p.1 ω ∂m p.1 = ∫ ω, f3 p ω ∂m p.1 + ∫ ω, f4 p ω ∂m p.1 + ∑ i, ∫ ω, fX i p ω ∂m p.1 := by
    filter_upwards [i3.1, i4.1, ae_all_iff.2 fun i => (iX i).1] with p a3 a4 aX
    simp only [e p]
    have h1 : Integrable (fun ω => ∑ i, fX i p ω) (m p.1) := integrable_finset_sum _ fun i _ => aX i
    have h2 : Integrable (fun ω => f3 p ω + f4 p ω) (m p.1) := a3.add a4
    rw [integral_add h2 h1, integral_add a3 a4, integral_finset_sum _ fun i _ => aX i]
  have I0 := integral_fun_fst (μ := π) (ν := ν) (fun θ => ∫ ω, f0 θ ω ∂m θ)
  rw [measureReal_univ_eq_one, one_smul] at I0
  have h1 : Integrable (fun p => ∑ i, ∫ ω, fX i p ω ∂m p.1) (π.prod ν) := integrable_finset_sum _ fun i _ => (iX i).2
  have h2 : Integrable (fun p => ∫ ω, f3 p ω ∂m p.1 + ∫ ω, f4 p ω ∂m p.1) (π.prod ν) := i3.2.add i4.2
  rw [← I0, integral_congr_ae key, integral_add h2 h1, integral_add i3.2 i4.2, integral_finset_sum _ fun i _ => (iX i).2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_prod_symm _ (iX i).2]
  exact integral_congr_ae (h.mono fun q hq => hq i)
theorem absR {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {N : ℕ} (ν : Measure T) (m : Measure Ω) (fd : T → Ω → ℂ) (D Y : Fin N → T → Ω → ℂ)
    (iD : ∀ i, (∀ᵐ p ∂ν, Integrable (D i p) m) ∧ Integrable (fun p => ∫ ω, D i p ω ∂m) ν) (iY : ∀ i, (∀ᵐ p ∂ν, Integrable (Y i p) m) ∧ Integrable (fun p => ∫ ω, Y i p ω ∂m) ν)
    (e : ∀ q ω, fd q ω = ∑ i, Y i q ω - ∑ i, D i q ω) : ∫ q, ∫ ω, fd q ω ∂m ∂ν = ∑ i, ∫ q, ∫ ω, Y i q ω ∂m ∂ν - ∑ i, ∫ q, ∫ ω, D i q ω ∂m ∂ν := by
  have h1 : Integrable (fun p => ∑ i, ∫ ω, D i p ω ∂m) ν := integrable_finset_sum _ fun i _ => (iD i).2
  have h2 : Integrable (fun p => ∑ i, ∫ ω, Y i p ω ∂m) ν := integrable_finset_sum _ fun i _ => (iY i).2
  rw [← integral_finset_sum _ fun i _ => (iD i).2, ← integral_finset_sum _ fun i _ => (iY i).2, ← integral_sub h2 h1]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i => (iD i).1, ae_all_iff.2 fun i => (iY i).1] with q a b
  have h1 : Integrable (fun ω => ∑ i, D i q ω) m := integrable_finset_sum _ fun i _ => a i
  have h2 : Integrable (fun ω => ∑ i, Y i q ω) m := integrable_finset_sum _ fun i _ => b i
  simp only [e q]
  rw [integral_sub h2 h1, integral_finset_sum _ fun i _ => a i, integral_finset_sum _ fun i _ => b i]
theorem absQ {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {N : ℕ} (ν : Measure T) (m : Measure Ω) [SFinite ν] [SFinite m] (E : Ω → ℂ) (D : Fin N → T → Ω → ℂ) (mE : Measurable E) (mD : ∀ i, Measurable fun p : T × Ω => D i p.1 p.2) [IsFiniteMeasure ν]
    (B : Fin N → ℝ) (iD : ∀ i, (∀ᵐ p ∂ν, Integrable (fun ω => E ω * D i p ω) m ∧ ∫ ω, ‖E ω * D i p ω‖ ∂m ≤ B i) ∧ Integrable (fun p => ∫ ω, E ω * D i p ω ∂m) ν) :
    ∫ ω, E ω * (-∫ q, ∑ i, D i q ω ∂ν) ∂m = -∑ i, ∫ q, ∫ ω, E ω * D i q ω ∂m ∂ν := by
  have iS : ∀ i, Integrable (fun p : T × Ω => E p.2 * D i p.1 p.2) (ν.prod m) := fun i => by
    refine (integrable_prod_iff ((mE.comp measurable_snd).mul (mD i)).aestronglyMeasurable).2 ⟨(iD i).1.mono fun q h => h.1, ?_⟩
    refine Integrable.of_bound ((mE.comp measurable_snd).mul (mD i)).aestronglyMeasurable.norm.integral_prod_right' (B i) ((iD i).1.mono fun q h => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact h.2
  have iS2 : Integrable (fun p : T × Ω => E p.2 * ∑ i, D i p.1 p.2) (ν.prod m) := by
    simp only [Finset.mul_sum]; exact integrable_finset_sum _ fun i _ => iS i
  calc _ = -∫ ω, ∫ q, E ω * ∑ i, D i q ω ∂ν ∂m := by
        rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        dsimp only; rw [integral_const_mul]; ring
    _ = -∫ q, ∫ ω, E ω * ∑ i, D i q ω ∂m ∂ν := by rw [integral_integral_swap (f := fun q ω => E ω * ∑ i, D i q ω) iS2]
    _ = _ := by
        rw [← integral_finset_sum _ fun i _ => (iD i).2]
        congr 1
        refine integral_congr_ae ((ae_all_iff.2 fun i => (iD i).1).mono fun q h => ?_)
        dsimp only
        rw [← integral_finset_sum _ fun i _ => (h i).1]
        exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Finset.mul_sum])
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
  (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) (hk : OkC ok) (st : StartS mG ok agree c R₀ j U F)
  (h4 : 69984 * c.Cv ^ 2 ≤ c.C4) (hN : ∀ a, (U.sup a).Nonempty) (cut : CutR M g)
  (off : ∀ Q ω ω' G G', M.ext Q ω G = M.ext Q ω' G' → ∀ X, Disjoint X (M.cells Q) → Same M agree X (ω, G) (ω', G')) (ev : Ev M mG g)
  {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1))
local notation "RR" => c.Rj R₀ j
local notation "VV" => Vpot U F (c.Rj R₀ j) (2 ^ j) j
local notation "NN" => M.nT g (c.Rj R₀ j)
variable {a : F.ι} (ha : Elig (2 ^ j) (F.lab a)) {Go : ML M} (hGo : ∀ z ∈ Go, M.mcell z ∉ M.B (F.lab a).anchor (32 * c.Rj R₀ j))
  {H : M.Hist → ML M → ℂ} {K : ℝ≥0} (hE : EO mG g (fun ω G => dn U (Vpot U F (c.Rj R₀ j) (2 ^ j) j) y ω G * H ω G) K)
  (hH : ∀ p q : M.Hist × ML M, Same M agree (Finset.univ \ M.B (F.lab a).anchor (32 * c.Rj R₀ j)) p q → H p.1 p.2 = H q.1 q.2)
local notation "EE" => fun (ω : M.Hist) (G : ML M) => dn U (Vpot U F (c.Rj R₀ j) (2 ^ j) j) y ω G * H ω G
include hM hc th st hy in
theorem ehp : ∃ h : (M.Hist × ML M) × (F.lab a).Θ → ℂ, Measurable h ∧ ∀ᵐ p ∂(F.lab a).π.prod (M.trLaw (F.lab a).anchor RR NN), ((∀ ω G, (F.lab a).f ω G p.1.1 p.1.2 y = h ((ω, G), p.1)) ∧ (∀ ω G, ‖(F.lab a).f ω G p.1.1 p.1.2 y‖ ≤ (F.lab a).A)) ∧
    TCl (F.lab a).anchor RR p.2 := by
  have lo := lo_a hM hc th st hy (a := a)
  obtain ⟨h, mh, eh⟩ := lo.ex
  haveI := lo.prob
  have hT := tr_ok hM hc th st (F.lab a).anchor NN
  haveI := hT.1
  refine ⟨h, mh, ((Measure.quasiMeasurePreserving_fst (μ := (F.lab a).π) (ν := M.trLaw (F.lab a).anchor RR NN)).ae (p := fun θ => (∀ ω G, (F.lab a).f ω G θ.1 θ.2 y = h ((ω, G), θ)) ∧ (∀ ω G, ‖(F.lab a).f ω G θ.1 θ.2 y‖ ≤ (F.lab a).A)) (eh.mono fun θ h => ⟨h.1, h.2.1⟩)).and
    ((Measure.quasiMeasurePreserving_snd (μ := (F.lab a).π) (ν := M.trLaw (F.lab a).anchor RR NN)).ae hT.2)⟩
section meas
include ev
theorem mk_m (lm : Measurable (F.lab a).marks) : Measurable fun p : (F.lab a).Θ × Tr M NN => (F.lab a).marks p.1.1 ∪ Go := ev.un.comp ((lm.comp (measurable_fst.comp measurable_fst)).prodMk measurable_const)
theorem m2_ (lm : Measurable (F.lab a).marks) : Measurable fun p : ((F.lab a).Θ × Tr M NN) × M.Hist => (p.1.2, p.2, (F.lab a).marks p.1.1.1 ∪ Go) :=
  (measurable_snd.comp measurable_fst).prodMk (measurable_snd.prodMk ((mk_m ev lm).comp measurable_fst))
theorem m1_ (lm : Measurable (F.lab a).marks) {h : (M.Hist × ML M) × (F.lab a).Θ → ℂ} (mh : Measurable h) : Measurable fun p : ((F.lab a).Θ × Tr M NN) × M.Hist => h ((p.2, (F.lab a).marks p.1.1.1 ∪ Go), p.1.1) :=
  mh.comp ((measurable_snd.prodMk ((mk_m (a := a) (c := c) (R₀ := R₀) (j := j) ev lm).comp measurable_fst)).prodMk (measurable_fst.comp measurable_fst))
theorem cmp_ {φ : Tr M NN → M.Hist → ML M → ℂ} (h : Measurable fun p : Tr M NN × M.Hist × ML M => φ p.1 p.2.1 p.2.2) (lm : Measurable (F.lab a).marks) :
    Measurable fun p : ((F.lab a).Θ × Tr M NN) × M.Hist => φ p.1.2 p.2 ((F.lab a).marks p.1.1.1 ∪ Go) := h.comp (m2_ ev lm)
end meas
include hM hc th hk st ev hy hE in
theorem P3_ : (∀ᵐ p ∂(F.lab a).π.prod (M.trLaw (F.lab a).anchor RR NN), Integrable (fun ω => EE ω ((F.lab a).marks p.1.1 ∪ Go) * ((F.lab a).f ω ((F.lab a).marks p.1.1 ∪ Go) p.1.1 p.1.2 y * (M.fail g p.2 ω ((F.lab a).marks p.1.1 ∪ Go) : ℂ))) (M.mu g ((F.lab a).marks p.1.1 ∪ Go))) ∧
    Integrable (fun p : (F.lab a).Θ × Tr M NN => ∫ ω, EE ω ((F.lab a).marks p.1.1 ∪ Go) * ((F.lab a).f ω ((F.lab a).marks p.1.1 ∪ Go) p.1.1 p.1.2 y * (M.fail g p.2 ω ((F.lab a).marks p.1.1 ∪ Go) : ℂ)) ∂M.mu g ((F.lab a).marks p.1.1 ∪ Go)) ((F.lab a).π.prod (M.trLaw (F.lab a).anchor RR NN)) := by
  have lo := lo_a hM hc th st hy (a := a)
  obtain ⟨h, mh, eh⟩ := ehp hM hc th st hy (a := a)
  haveI := lo.prob
  haveI := (tr_ok hM hc th st (F.lab a).anchor NN).1
  have A0 := lo.A0
  have P := par ev hE ((F.lab a).π.prod (M.trLaw (F.lab a).anchor RR NN)) (fun p => (F.lab a).marks p.1.1 ∪ Go) (mk_m ev lo.mm) (fun p ω => (F.lab a).f ω ((F.lab a).marks p.1.1 ∪ Go) p.1.1 p.1.2 y * (M.fail g p.2 ω ((F.lab a).marks p.1.1 ∪ Go) : ℂ))
    (fun p ω => h ((ω, (F.lab a).marks p.1.1 ∪ Go), p.1) * (M.fail g p.2 ω ((F.lab a).marks p.1.1 ∪ Go) : ℂ)) ((m1_ ev lo.mm mh).mul (Complex.measurable_ofReal.comp ((failm hM NN).comp (m2_ ev lo.mm))))
    (eh.mono fun p h1 => funext fun ω => by dsimp only; rw [h1.1.1]) (b := (F.lab a).A * 1) (mul_nonneg A0 zero_le_one)
    (eh.mono fun p h1 ω => by
      rw [norm_mul]
      refine mul_le_mul (h1.1.2 _ _) ?_ (norm_nonneg _) A0
      rcases fail01 (g := g) p.2 ω ((F.lab a).marks p.1.1 ∪ Go) with h | h <;> rw [h] <;> simp)
  exact ⟨P.1.mono fun _ h => h.1, P.2⟩
include hM hc th hk st in
theorem m4_ (n : ℕ) : Measurable fun p : Tr M n × M.Hist × ML M => s4 U F RR (2 ^ j) j y p.1 p.2.1 p.2.2 := by
  have h := mr4 hM hc th hk st y n
  unfold s4 fs; exact h
include hM hc th hk st h4 hy in
theorem s4_le (b : M.Pt) (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ q : Tr M n, TCl b RR q → ∀ ω G, ‖s4 U F RR (2 ^ j) j y q ω G‖ ≤ B := by
  have e0 := eps0 hM hc th hk st
  refine ⟨∑ i : Fin n, 1 * c.eps R₀ j, Finset.sum_nonneg fun _ _ => by rw [one_mul]; exact e0, fun q hq ω G => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  rw [norm_mul]; exact mul_le_mul (fs_le _ _ _ _) (res_le hM hc th hk st h4 (hq i) hy _ _) (norm_nonneg _) zero_le_one
include hM hc th hk st h4 ev hy hE in
theorem P4_ : (∀ᵐ p ∂(F.lab a).π.prod (M.trLaw (F.lab a).anchor RR NN), Integrable (fun ω => EE ω ((F.lab a).marks p.1.1 ∪ Go) * ((F.lab a).f ω ((F.lab a).marks p.1.1 ∪ Go) p.1.1 p.1.2 y * s4 U F RR (2 ^ j) j y p.2 ω ((F.lab a).marks p.1.1 ∪ Go))) (M.mu g ((F.lab a).marks p.1.1 ∪ Go))) ∧
    Integrable (fun p : (F.lab a).Θ × Tr M NN => ∫ ω, EE ω ((F.lab a).marks p.1.1 ∪ Go) * ((F.lab a).f ω ((F.lab a).marks p.1.1 ∪ Go) p.1.1 p.1.2 y * s4 U F RR (2 ^ j) j y p.2 ω ((F.lab a).marks p.1.1 ∪ Go)) ∂M.mu g ((F.lab a).marks p.1.1 ∪ Go)) ((F.lab a).π.prod (M.trLaw (F.lab a).anchor RR NN)) := by
  have lo := lo_a hM hc th st hy (a := a)
  obtain ⟨h, mh, eh⟩ := ehp hM hc th st hy (a := a)
  haveI := lo.prob
  haveI := (tr_ok hM hc th st (F.lab a).anchor NN).1
  have A0 := lo.A0
  obtain ⟨B, B0, hB⟩ := s4_le hM hc th hk st h4 hy (F.lab a).anchor NN
  have m4 : Measurable fun p : ((F.lab a).Θ × Tr M NN) × M.Hist => s4 U F RR (2 ^ j) j y p.1.2 p.2 ((F.lab a).marks p.1.1.1 ∪ Go) := cmp_ (φ := s4 U F RR (2 ^ j) j y) ev (m4_ hM hc th hk st (y := y) NN) lo.mm
  have P := par ev hE ((F.lab a).π.prod (M.trLaw (F.lab a).anchor RR NN)) (fun p => (F.lab a).marks p.1.1 ∪ Go) (mk_m ev lo.mm) (fun p ω => (F.lab a).f ω ((F.lab a).marks p.1.1 ∪ Go) p.1.1 p.1.2 y * s4 U F RR (2 ^ j) j y p.2 ω ((F.lab a).marks p.1.1 ∪ Go))
    (fun p ω => h ((ω, (F.lab a).marks p.1.1 ∪ Go), p.1) * s4 U F RR (2 ^ j) j y p.2 ω ((F.lab a).marks p.1.1 ∪ Go)) ((m1_ ev lo.mm mh).mul m4)
    (eh.mono fun p h1 => funext fun ω => by dsimp only; rw [h1.1.1]) (b := (F.lab a).A * B) (mul_nonneg A0 B0)
    (eh.mono fun p h1 ω => by
      rw [norm_mul]
      exact mul_le_mul (h1.1.2 _ _) (hB _ h1.2 _ _) (norm_nonneg _) A0)
  exact ⟨P.1.mono fun _ h => h.1, P.2⟩
include hM hc th hk st h4 ev hy hE in
theorem PX_ (i : Fin NN) : (∀ᵐ p ∂(F.lab a).π.prod (M.trLaw (F.lab a).anchor RR NN), Integrable (fun ω => XX U VV H (F.lab a) Go y p.2 i p.1 ω) (M.mu g ((F.lab a).marks p.1.1 ∪ Go))) ∧
    Integrable (fun p : (F.lab a).Θ × Tr M NN => ∫ ω, XX U VV H (F.lab a) Go y p.2 i p.1 ω ∂M.mu g ((F.lab a).marks p.1.1 ∪ Go)) ((F.lab a).π.prod (M.trLaw (F.lab a).anchor RR NN)) := by
  have lo := lo_a hM hc th st hy (a := a)
  obtain ⟨h, mh, eh⟩ := ehp hM hc th st hy (a := a)
  haveI := lo.prob
  haveI := (tr_ok hM hc th st (F.lab a).anchor NN).1
  have A0 := lo.A0
  have P := par ev hE ((F.lab a).π.prod (M.trLaw (F.lab a).anchor RR NN)) (fun p => (F.lab a).marks p.1.1 ∪ Go) (mk_m ev lo.mm) (fun p ω => (F.lab a).f ω ((F.lab a).marks p.1.1 ∪ Go) p.1.1 p.1.2 y * (fs g p.2 i ω ((F.lab a).marks p.1.1 ∪ Go) * Complex.exp (-(VV).on (M.cells (p.2.2 i)) y ω ((F.lab a).marks p.1.1 ∪ Go))))
    (fun p ω => Xg U VV H (F.lab a) h Go y p.2 i p.1 ω) (Xg_m hM hc th hk st ev lo.mm mh i)
    (eh.mono fun p h1 => funext fun ω => by unfold Xg; dsimp only; rw [h1.1.1]) (b := (F.lab a).A * (1 * Real.exp 1)) (mul_nonneg A0 (by positivity))
    (eh.mono fun p h1 ω => by
      have := Xg_bd hM hc th hk st h4 hy (H := H) (Go := Go) h1.2 i (h := h) (θ := p.1) (fun ω G => by rw [← h1.1.1]; exact h1.1.2 ω G) ω
      unfold Xg at this; rw [← h1.1.1] at this; exact this)
  exact ⟨P.1.mono fun _ h => h.1, P.2⟩
include hM hc th hk st h4 hN cut off ev hy ha hGo hE hH in
/-- the true label side: `t₁(A) = failed + true residual + ∑_i ∫_q C_i(q)` -/
theorem sideT : t1 EE Go (F.lab a) y = t1 EE Go (failed RR (2 ^ j) (F.lab a)) y + t1 EE Go (trueRes U F RR (2 ^ j) j (c.eps R₀ j) (F.lab a)) y +
    ∑ i : Fin NN, ∫ q, ∫ ω, YY U VV H (F.lab a) Go y q i ω ∂M.mu g Go ∂M.trLaw (F.lab a).anchor RR NN := by
  have hT := tr_ok hM hc th st (F.lab a).anchor NN
  haveI := hT.1
  have lp := (lo_a hM hc th st hy (a := a)).prob
  rw [t_fail lp hT.1, t_tru hT.1 (st.lab a).1.prob fun i => ((st.lab a).1.tri i).1]
  unfold t1
  refine absT (F.lab a).π (M.trLaw (F.lab a).anchor RR NN) (fun θ => M.mu g ((F.lab a).marks θ.1 ∪ Go)) _ _ _ (fun i p ω => XX U VV H (F.lab a) Go y p.2 i p.1 ω) (P3_ hM hc th hk st ev hy hE) (P4_ hM hc th hk st h4 ev hy hE) (PX_ hM hc th hk st h4 ev hy hE)
    (fun p ω => ?_) _ (hT.2.mono fun q hq i => trial_eq hM hc th hk st h4 hN cut off ev hy ha hGo hE hH hq i)
  have s := fs_sum (g := g) p.2 ω ((F.lab a).marks p.1.1 ∪ Go)
  have s2 : s4 U F RR (2 ^ j) j y p.2 ω ((F.lab a).marks p.1.1 ∪ Go) = ∑ i, fs g p.2 i ω ((F.lab a).marks p.1.1 ∪ Go) -
      ∑ i, fs g p.2 i ω ((F.lab a).marks p.1.1 ∪ Go) * Complex.exp (-(VV).on (M.cells (p.2.2 i)) y ω ((F.lab a).marks p.1.1 ∪ Go)) := by
    unfold s4; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    unfold resF; ring
  unfold XX
  rw [← Finset.mul_sum, ← Finset.mul_sum, s2, eq_sub_of_add_eq s]; ring
set_option maxHeartbeats 2000000 in
include hM hc th hk st h4 hN cut off ev hy hGo hE hH in
/-- the dummy side -/
theorem sideD (ha : Elig (2 ^ j) (F.lab a)) : t1 EE Go (Particle.asLabel U F RR (2 ^ j) c.c₀ (.inr ⟨a, ha⟩)) y = t1 EE Go (dumRes U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (F.lab a)) y -
    ∑ i : Fin NN, ∫ q, ∫ ω, YY U VV H (F.lab a) Go y q i ω ∂M.mu g Go ∂M.trLaw (F.lab a).anchor RR NN := by
  have hT := tr_ok hM hc th st (F.lab a).anchor NN
  haveI := hT.1
  haveI := ev.fin Go
  have hn := hn4_ hM hc th hGo
  have b0 : 0 ≤ (F.lab a).book c.c₀ := book0 (st.lab a).1.A0 _
  have mD : ∀ i : Fin NN, Measurable fun p : Tr M NN × M.Hist => GAi U (F.lab a) y p.1 i p.2 Go := fun i => GAi_meas hM st (El.of hM hc th st a ha) y i Go
  have bD : ∀ᵐ q ∂M.trLaw (F.lab a).anchor RR NN, ∀ i ω, ‖GAi U (F.lab a) y q i ω Go‖ ≤ 3 * (F.lab a).book c.c₀ := hT.2.mono fun q hq i ω => GAi_le hM hc th hk st (El.of hM hc th st a ha) hq i hn hy
  have PD : ∀ i : Fin NN, _ := fun i => par ev hE (M.trLaw (F.lab a).anchor RR NN) (fun _ => Go) measurable_const (fun q ω => GAi U (F.lab a) y q i ω Go) (fun q ω => GAi U (F.lab a) y q i ω Go) (mD i) (ae_of_all _ fun _ => rfl) (b := 3 * (F.lab a).book c.c₀) (by positivity) (bD.mono fun q h => h i)
  have PY : ∀ i : Fin NN, _ := fun i => par ev hE (M.trLaw (F.lab a).anchor RR NN) (fun _ => Go) measurable_const (fun q ω => GAi U (F.lab a) y q i ω Go * Complex.exp (-(VV).on (M.cells (q.2 i)) y ω Go)) _ (Yg_m hM hc th hk st ha i) (ae_of_all _ fun _ => rfl)
    (b := 3 * (F.lab a).book c.c₀ * Real.exp 1) (by positivity) (hT.2.mono fun q hq ω => Yg_bd hM hc th hk st h4 hy ha hGo hq i ω)
  have mE : Measurable fun ω => dn U VV y ω Go * H ω Go := hE.meas.comp (measurable_id.prodMk measurable_const)
  rw [t_D c.c₀ (⟨a, ha⟩ : {a : F.ι // Elig (2 ^ j) (F.lab a)}) hn, t_dum hT.1 (2 ^ j) j c.c₀ (c.eps R₀ j) hn]
  rw [absQ (M.trLaw (F.lab a).anchor RR NN) (M.mu g Go) _ _ mE mD _ PD]
  rw [absR (M.trLaw (F.lab a).anchor RR NN) (M.mu g Go) _ (fun i q ω => dn U VV y ω Go * H ω Go * GAi U (F.lab a) y q i ω Go) (fun i q ω => YY U VV H (F.lab a) Go y q i ω) (fun i => ⟨(PD i).1.mono fun _ h => h.1, (PD i).2⟩) (fun i => ⟨(PY i).1.mono fun _ h => h.1, (PY i).2⟩) ?_]
  · ring
  · intro q ω
    have s2 : ∑ i, GAi U (F.lab a) y q i ω Go * resF U F RR (2 ^ j) j (q.2 i) y ω Go = ∑ i, GAi U (F.lab a) y q i ω Go - ∑ i, GAi U (F.lab a) y q i ω Go * Complex.exp (-(VV).on (M.cells (q.2 i)) y ω Go) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      unfold resF; ring
    unfold YY
    rw [← Finset.mul_sum, ← Finset.mul_sum, s2]; ring
include hM hc th hk st h4 hN cut off ev hy ha hGo hE hH in
/-- **Step 3**, one eligible label, the other components fixed -/
theorem single : t1 (fun ω G => dn U VV y ω G * H ω G) Go (F.lab a) y + t1 (fun ω G => dn U VV y ω G * H ω G) Go (Particle.asLabel U F RR (2 ^ j) c.c₀ (.inr ⟨a, ha⟩)) y =
    t1 (fun ω G => dn U VV y ω G * H ω G) Go (failed RR (2 ^ j) (F.lab a)) y + t1 (fun ω G => dn U VV y ω G * H ω G) Go (trueRes U F RR (2 ^ j) j (c.eps R₀ j) (F.lab a)) y +
    t1 (fun ω G => dn U VV y ω G * H ω G) Go (dumRes U F RR (2 ^ j) j c.c₀ (c.eps R₀ j) (F.lab a)) y := by
  rw [sideT hM hc th hk st h4 hN cut off ev hy ha hGo hE hH, sideD hM hc th hk st h4 hN cut off ev hy hGo hE hH ha]; ring
end FH.PF.CN
#print axioms FH.PF.CN.single
