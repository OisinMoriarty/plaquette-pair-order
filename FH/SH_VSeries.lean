/-
  Strong convergence of the explicit boundary layers and identification
  of their weak normal trace. The series estimate uses the concrete
  proof in HX_WC to keep the same face tables as SH_VLayer.
-/
import FH.SH_VLayer
import FH.ER_CmpD
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


theorem series {l : Flux} {α A : ℝ} (hl : FHE.Additive l)
    (h : FHE.E14 α A l) (hα : 0 < α) (ht : FHE.tot l = 0) :
    L2v Q (Uinf l) ∧
    Tendsto (fun j => Real.sqrt (en Q fun x => Uinf l x - Uj W0 Wi l j x)) atTop (𝓝 0) ∧
    ∀ f, Smooth f → Tendsto (fun j => FHE.pairJ l j f) atTop (𝓝 (ip Q (Uinf l) (grad f))) := by
  set g : ℝ := 2 ^ (-(α / 2)) with hg
  have g0 : 0 < g := by positivity
  have g1 : g < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have gp : ∀ i : ℕ, (2:ℝ) ^ (-(α * i / 2)) = g ^ i := fun i => by rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  have g1' : 0 < 1 - g := by linarith
  have hA := FHE.E14_nn h
  have wL : ∀ i, L2v Q (Wi i l) := fun i => (RT_bdd _ _).L2
  have ipj : ∀ j f, Smooth f → ip Q (Uj W0 Wi l j) (grad f) = FHE.pairJ l j f := fun j f hf => by
    induction j with
    | zero => have : Uj W0 Wi l 0 = W0 l := by funext x; simp [Uj]
              rw [this]; exact W0_ip ht hf
    | succ j ih =>
      rw [Uj_succ, ip_comm, ip_add (L2v_cont (grad_cont' hf)) (Uj_L2 l j) (wL j), ip_comm, ih, ip_comm, Wi_ip hl j hf]; ring
  have wen : ∀ i, Real.sqrt (en Q (Wi i l)) ≤ 4 * Real.sqrt A * g ^ i := fun i => by rw [← gp]; exact Wi_en hl h hα i
  -- differences of partial sums
  have dif : ∀ j m, Real.sqrt (en Q fun x => Uj W0 Wi l (j + m) x - Uj W0 Wi l j x) ≤ 4 * Real.sqrt A * g ^ j * ((1 - g ^ m) / (1 - g)) := fun j m => by
    induction m with
    | zero => simp [en, FHE.sq]
    | succ m ih =>
      have e : (fun x => Uj W0 Wi l (j + (m + 1)) x - Uj W0 Wi l j x) = fun x => (Uj W0 Wi l (j + m) x - Uj W0 Wi l j x) + Wi (j + m) l x := by
        funext x; rw [← add_assoc, Uj_succ]; funext k; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [e]
      refine (en_tri ((Uj_L2 l _).sub (Uj_L2 l _)) (wL _)).trans ((add_le_add ih (wen _)).trans (le_of_eq ?_))
      rw [pow_add, pow_succ]; field_simp; ring
  have dif' : ∀ j m, Real.sqrt (en Q fun x => Uj W0 Wi l (j + m) x - Uj W0 Wi l j x) ≤ 4 * Real.sqrt A * g ^ j / (1 - g) := fun j m => (dif j m).trans (by
    rw [← mul_div_assoc]; have hc : 0 ≤ 4 * Real.sqrt A * g ^ j := by positivity
    have hc' : 1 - g ^ m ≤ 1 := by linarith [pow_pos g0 m]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hc hc') g1'.le)
  have lim : ∀ x, Tendsto (fun j => Uj W0 Wi l j x) atTop (𝓝 (Uinf l x)) := fun x => by
    obtain ⟨J, hJ⟩ := Uinf_ev l x
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨J, hJ⟩)
  have Um : Measurable (Uinf l) := measurable_of_tendsto_metrizable (fun j => (Uj_L2 l j).1) (tendsto_pi_nhds.2 lim)
  have cl : ∀ j, L2v Q (fun x => Uinf l x - Uj W0 Wi l j x) ∧ Real.sqrt (en Q fun x => Uinf l x - Uj W0 Wi l j x) ≤ 4 * Real.sqrt A * g ^ j / (1 - g) := fun j =>
    en_lim (F := fun m x => Uj W0 Wi l (j + m) x - Uj W0 Wi l j x) (by positivity) (fun m => (Uj_L2 l _).sub (Uj_L2 l _)) (Um.sub (Uj_L2 l j).1)
      (Eventually.of_forall fun x => (((lim x).comp (tendsto_add_atTop_nat j)).congr fun m => by simp [add_comm]).sub_const _) (Eventually.of_forall fun m => dif' j m)
  have UL : L2v Q (Uinf l) := by have := (cl 0).1.add (Uj_L2 l 0); simpa using this
  have lt0 : Tendsto (fun j => Real.sqrt (en Q fun x => Uinf l x - Uj W0 Wi l j x)) atTop (𝓝 0) := by
    have lim0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one g0.le g1).const_mul (4 * Real.sqrt A)).div_const (1-g)
    rw [mul_zero,zero_div] at lim0
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun j => (cl j).2) lim0
  refine ⟨UL,lt0,fun f hf => ?_⟩
  have li := lt0.mul_const (Real.sqrt (en Q (grad f)))
  rw [zero_mul] at li
  have hp := L2v_cont (grad_cont' hf)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) li)
  rw [dist_comm, Real.dist_eq, ← ipj j f hf,ip_comm Q (Uinf l),ip_comm Q (Uj W0 Wi l j),
    ← ip_sub hp UL (Uj_L2 l j),ip_comm]
  exact FHE.cs (UL.sub (Uj_L2 l j)) hp

theorem layer_zero {l : FluxSys_D} (hl : FH.E14 l) (ht : FH.tot l = 0)
    {U : V → V} (hU : L2v Q U) (hN : IsNormal U l) :
    L2v Q (Uinf (toF l)) ∧ WeakZero (fun x => U x - Uinf (toF l) x) ∧
    Tendsto (fun j => Real.sqrt (en Q fun x => Uinf (toF l) x - Uj W0 Wi (toF l) j x))
      atTop (𝓝 0) := by
  obtain ⟨ha,α,A,hα,-,h⟩ := hl
  obtain ⟨hL,hlim,hpair⟩ := series (add_eq ha) (E14_eq h) hα ((tot_eq l).symm.trans ht)
  refine ⟨hL,fun f hf => ?_,hlim⟩
  have h' := hN f hf
  rw [show FH.pairJ l f = (fun j => FHE.pairJ (toF l) j f) from funext (FHE.pair_eq l f),
    FHE.work_eq] at h'
  rw [ip_comm,ip_sub (L2v_cont (grad_cont' hf)) hU hL,ip_comm Q (grad f),ip_comm Q (grad f),
    tendsto_nhds_unique h' (hpair _ hf),sub_self]

#print axioms series
#print axioms layer_zero
end FH.QG.SH.VF
