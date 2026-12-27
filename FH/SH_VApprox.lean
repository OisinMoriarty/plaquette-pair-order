/-
  Dyadic Raviart–Thomas interpolation for arbitrary square-integrable
  fields with the prescribed weak normal trace. The boundary data are
  exact at every mesh. Only the field approximation incurs an error.
-/
import FH.SH_VSeries
import FH.SH_VSample
import FH.HX_WF
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


theorem sample_limit {W : V → V} (h : Continuous W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Real.sqrt (en Q (fun x => RT n (sample n W) x - W x)) ≤ ε := by
  filter_upwards [sample_close h (show 0 < ε / 2 by positivity)] with n hn
  have H := (RT_bdd n (sample n W)).L2.sub (L2v_cont h)
  refine Real.sqrt_le_iff.2 ⟨hε.le,?_⟩
  have hq : ∀ᵐ x ∂volume.restrict Q, FHE.sq (RT n (sample n W) x - W x) ≤ ε^2 := by
    have hm : ∀ᵐ x ∂volume.restrict Q, x ∈ ⋃ k : Cx n, cell n k := by
      rw [Measure.restrict_congr_set (Q_cells n)]
      exact ae_restrict_mem (MeasurableSet.iUnion fun k => meas_oc _ _)
    filter_upwards [hm] with x hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.1 hx
    calc
      _ ≤ ∑ _i : Fin 3, (ε / 2)^2 := Finset.sum_le_sum fun i _ => by
        rw [Pi.sub_apply,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hn k x hk i) 2
      _ ≤ ε^2 := by simp; nlinarith [sq_nonneg ε]
  exact (integral_mono_ae H.isq (integrableOn_const volQ_lt.ne) hq).trans
    (by rw [setIntegral_const,volQ1,one_smul])

theorem interp {l : FluxSys_D} (hl : FH.E14 l) (ht : FH.tot l = 0)
    {U : V → V} (hU : L2v Q U) (hN : IsNormal U l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ φ, balanced n φ ∧ normal n (toF l) φ ∧
      en Q (fun x => RT n φ x - U x) ≤ ε^2 := by
  obtain ⟨hL, hw, hlim⟩ := layer_zero hl ht hU hN
  let V₀ := Uinf (toF l)
  let D : V → V := fun x => U x - V₀ x
  have hD : L2v Q D := hU.sub hL
  obtain ⟨W,hW,he⟩ := sm_zero hD hw (show 0 < (ε / 3)^2 by positivity)
  have hp : 0 < ε/3 := by positivity
  filter_upwards [sample_limit hW.cont hp, hlim.eventually_le_const hp] with n hn hk
  let φ := layers (toF l) n
  let ψ := sample n W
  refine ⟨φ + ψ,?_,?_,?_⟩
  · intro k h
    refine Eq.trans (b := (∑ i, (φ i (up k i) - φ i k)) + ∑ i, (ψ i (up k i) - ψ i k)) ?_ ?_
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply]
      ring
    · rw [layers_bal (add_eq hl.1) ((tot_eq l).symm.trans ht) n k h,sample_bal hW k h, add_zero]
  · intro F q hq
    rw [show signed n (φ + ψ) F q = signed n φ F q + signed n ψ F q by simp [signed,mul_add],
      layers_bd (toF l) n F q hq, sample_bd hW F q, add_zero]
  let G := Uj W0 Wi (toF l) n
  have hG : L2v Q G := Uj_L2 _ _
  have h1 := (RT_bdd n ψ).L2.sub (L2v_cont hW.cont)
  have h2 := (L2v_cont hW.cont).sub hD
  have h3 := hG.sub hL
  have ht' := en_tri (h1.add h2) h3
  have hd : en Q (fun x => G x - V₀ x) = en Q (fun x => V₀ x - G x) := by
    unfold en
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [FHE.sq,Pi.sub_apply]
      exact Finset.sum_congr rfl fun _ _ => by ring)
  have hmain : en Q (fun x => RT n (φ+ψ) x - U x) =
      en Q (fun x => (RT n ψ x - W x + (W x - D x)) + (G x - V₀ x)) := by
    unfold en
    rw [int_Q (((RT_bdd n _).L2.sub hU).isq) n,int_Q (((h1.add h2).add h3).isq) n]
    refine Finset.sum_congr rfl fun k _ => setIntegral_congr_fun (meas_oc n _) fun x hx => ?_
    have e := RT_lin n φ ψ 1 x
    simp only [one_smul,one_mul] at e
    have g : G x = RT n φ x := layers_realizes _ _ k x hx
    congr 1
    change RT n (fun i k => φ i k + ψ i k) x - U x = _
    rw [e,g]
    unfold D
    abel
  rw [hmain]
  have h4 : Real.sqrt (en Q (fun x => W x - D x)) ≤ ε/3 := Real.sqrt_le_iff.2 ⟨hp.le,he⟩
  have h5 : Real.sqrt (en Q (fun x => G x - V₀ x)) ≤ ε/3 := by rw [hd]; exact hk
  exact (Real.sqrt_le_iff.mp (ht'.trans
    ((add_le_add ((en_tri h1 h2).trans (add_le_add hn h4)) h5).trans (by linarith)))).2

#print axioms sample_limit
#print axioms interp
end FH.QG.SH.VF
