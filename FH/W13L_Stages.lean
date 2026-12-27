/-
FH.W13L_Stages. Induction over the stages of C.4 for the jets: all probed labels and corrections of every stage,
from the starting jets, the load of the probed weight, and the scalar expansion at zero rate.
(Copy of FH.W13_Stages for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Local
import FH.C86Z_Moments
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ newPotJ stageJ stepJ)
open FH.B86A (liftA lifted fee need)

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ C : ℝ}
  {F : Fam M 0} {W : InnerJ α M} {H : FamJ α F} {h : ℕ → ℝ} {N D : ℕ}

/-- the jets of the starting family -/
structure Start (mG : MeasurableSpace (ML M)) (ok : Finset M.Cell → ML M → Prop)
    (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (κ B : ℝ) (H : FamJ α F) : Prop where
  proj : H.Proj 0
  reg : ∀ a, LabReg mG agree (H.lab a)
  legal : ∀ a, Legal ok (H.lab a)
  bound : ∀ a, Bound κ (liftA B (F.lab a)).A (H.lab a)

/-- the state at the start of stage j -/
structure Inv (mG : MeasurableSpace (ML M)) (ok : Finset M.Cell → ML M → Prop)
    (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (D : ℕ) (h : ℕ → ℝ)
    (W : InnerJ α M) (H : FamJ α F) (j : ℕ) : Prop where
  pr : PotReg mG agree (stageJ W c R₀ H j).pot
  site : Site (stageJ W c R₀ H j).pot (∑ i ∈ Finset.range j, siteV c R₀ D i (h i))
  reg : ∀ a, LabReg mG agree ((stageJ W c R₀ H j).fam.lab a)
  legal : ∀ a, Legal ok ((stageJ W c R₀ H j).fam.lab a)
  bound : ∀ a, Bound c.κ (liftA (h j) ((stage c R₀ F j).2.lab a)).A ((stageJ W c R₀ H j).fam.lab a)

/-- the scalar expansion at the starts of the stages below N, the allowances, and smallness -/
structure Scalars (mG : MeasurableSpace (ML M)) (Ki : M.Cb → M.Hist → ℕ) (ok : Finset M.Cell → ML M → Prop)
    (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (C₅ R₀ : ℝ) (D : ℕ) (h : ℕ → ℝ) (F : Fam M 0) (N : ℕ) : Prop where
  hM : Mod6 M mG Ki ok 0 agree c C₅ R₀
  hc : c.Ok
  th : ThU c C₅ R₀
  hok : OkC ok
  st : ∀ j < N, StartS mG ok agree c R₀ j (stage c R₀ F j).1 (stage c R₀ F j).2
  decay : ∀ j, c.Rj R₀ j ^ c.ν ≤ (c.lam R₀ j - h j) * 2^j
  site : ∀ j < N, BLe c (lifted (h j) (stage c R₀ F j).2) (c.lam R₀ j - h j) 1
  pay : ∀ j < N, let p := stage c R₀ F j
    ∀ a, need p.1 p.2 (c.Rj R₀ j) (2^j) j D c.c₀ (c.eps R₀ j) (h j) (fee c R₀ (feeC c) D j (h j)) a ≤
      (liftA (h (j+1)) ((stage c R₀ F (j+1)).2.lab a)).A
  h0 : ∀ j, 0 ≤ h j
  small : ∀ j, ∑ i ∈ Finset.range j, siteV c R₀ D i (h i) ≤ 1
  fee1 : ∀ j, fee c R₀ (feeC c) D j (h j) ≤ 1

variable (S : Scalars mG Ki ok agree c C₅ R₀ D h F N) (hC : 1 ≤ C)
  (hB : absorb c (growth (C+8*c.Cv)) ≤ R₀) (hD : 67 ≤ D)
  (w0 : W.Proj 0) (wr : InReg agree W) (hw : ∀ j < N, Weights C (c.Rj R₀ j) Ki ok W)
include S hC hB hD w0 wr hw

omit w0 in
theorem known {j : ℕ} (hj : j < N) (hp : H.Proj 0) (hi : Inv mG ok agree c R₀ D h W H j) (w0 : W.Proj 0) (a) :
    Known mG ok agree Ki c C (c.Rj R₀ j) (h j) W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a) :=
  ⟨hi.legal a,hi.bound a,w0,(FH.C86Z.proj_stage w0 hp c R₀ j).1,(FH.C86Z.proj_stage w0 hp c R₀ j).2 a,
    wr,hi.pr,hi.reg a,hw j hj,_,S.small j,hi.site⟩

/-- the output at every eligible label -/
theorem Inv.output {j : ℕ} (hj : j < N) (hp : H.Proj 0) (hi : Inv mG ok agree c R₀ D h W H j)
    (a : {a // Elig (2^j) ((stage c R₀ F j).2.lab a)}) :
    LabelOutput (c.Rj R₀ j) c.c₀ (h j) D W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a.1) :=
  label_known S.hM S.hc S.th (S.st j hj) S.hok (FH.R6.CN.El.of S.hM S.hc S.th (S.st j hj) a.1 a.2) hC (S.h0 j) hB hD
    (known S hC hB hD wr hw hj hp hi w0 a.1)

theorem Inv.corr {j : ℕ} (hj : j < N) (hp : H.Proj 0) (hi : Inv mG ok agree c R₀ D h W H j) :
    Corr W (stageJ W c R₀ H j).pot (stageJ W c R₀ H j).fam (c.Rj R₀ j) c.c₀ (h j) D (2^j) :=
  fun a => (hi.output S hC hB hD w0 wr hw hj hp a).bound

theorem Inv.step {j : ℕ} (hj : j < N) (hp : H.Proj 0) (hi : Inv mG ok agree c R₀ D h W H j) :
    Inv mG ok agree c R₀ D h W H (j+1) := by
  have st := S.st j hj
  have R1 := FH.R6.Rj0 S.hc S.th.h1 j
  have out := fun a => hi.output S hC hB hD w0 wr hw hj hp a
  have cr := hi.corr S hC hB hD w0 wr hw hj hp
  have dec : 0 ≤ c.lam R₀ j - h j := by
    have := S.decay j
    have h2 : (0:ℝ) < 2^j := by positivity
    exact nonneg_of_mul_nonneg_left ((Real.rpow_nonneg R1.le _).trans this) h2
  have ns := new_site S.hM S.hc S.th st S.hok dec (S.site j hj) cr
  have f0 : 0 ≤ fee c R₀ (feeC c) D j (h j) := by unfold fee feeC; positivity
  have cost : Costs ok W (stageJ W c R₀ H j).pot (stageJ W c R₀ H j).fam c.κ (c.Rj R₀ j) c.c₀ (h j)
      (fee c R₀ (feeC c) D j (h j)) D (2^j) j := by
    refine ⟨hi.bound,cr,fun a => (out a).absolute,f0,fun a => ?_⟩
    refine (FH.R6.CN.tr_ok S.hM S.hc S.th st _ _).2.mono fun q hq i ω G => ?_
    exact res_mass S.hM S.hc S.th (hq i) ns (S.fee1 j) ω G
  refine ⟨hi.pr.add (newPot_reg S.hM S.hc S.th st wr hi.pr hi.reg), ?_,
    newFam_reg S.hM S.hc S.th S.hok st wr hi.pr hi.reg _,
    fam_legal S.hM S.hc S.th st S.hok hi.legal _ _, fun a => ?_⟩
  · rw [Finset.sum_range_succ]
    exact hi.site.add ns
  · exact (fam_bound S.hM S.hc S.th st S.hok cost (c.eps R₀ j) a).mono (S.pay j hj a)

/-- **all stages** -/
theorem inv_all (h0 : Start mG ok agree c.κ (h 0) H) : ∀ j ≤ N, Inv mG ok agree c R₀ D h W H j := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨PotReg.zero, by simpa using Site.zero, h0.reg, h0.legal, h0.bound⟩
  | succ j ih => exact fun hj => (ih (by omega)).step S hC hB hD w0 wr hw (by omega) h0.proj

/-- convergence and integrability at every stage below N -/
theorem moments_all (h0 : Start mG ok agree c.κ (h 0) H) : FH.C86Z.PrefixMoments W c R₀ H N := by
  intro j hj a ha
  have o := (inv_all S hC hB hD w0 wr hw h0 j hj.le).output S hC hB hD w0 wr hw hj h0.proj ⟨a,ha⟩
  refine ⟨o.ready.lists.mono fun q hq _ i ω G he had => ?_, o.ready.int⟩
  exact ⟨(hq i ω G he had).den,(hq i ω G he had).inner,(hq i ω G he had).outer⟩

#print axioms inv_all
#print axioms moments_all
end FH.W13.L
