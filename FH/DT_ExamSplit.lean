/-
A non-tilted tested trace factors into one transfer for each subbox, a toll for the crossing events, and the usual seam and cell costs.
-/
import FH.DT_ExamCut
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Exam
open Partition Mirror Inspect Temporal FH.F4
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {C e τ D : ℝ} {Ψ : FHG.MPot} {u : ℕ → ℝ} {K : ι → Finset ℕ} {i : ι} {l : ℕ}
variable {π : List Timed} {T : Finset ℕ} {R : Finset Site}


set_option maxHeartbeats 500000 in
theorem split (hd : b₀ ∣ m) (hm : 2 ≤ m) (w : Word)
    (dv : Dv I B (FHG.tbox m m) S) (hu : FH.KQ.Sup z Ψ)
    (pf : PrefixOn z m (Φp z m) D) (r : Schedule m l τ S I B u K X) :
    Split (FHG.tbox m m) S I B (incoming z.P (tor Φp z) m X w)
      (er (Real.exp (seamCost m z.P.ε₀ + pieceCost I B z.P.ε₀))) (Partition.toll z.P 0 (alphabet m))
      (costed z.P Ψ τ D m (wp m w) B u K) := by
  intro n ts ev ht htS L hp
  unfold incoming
  rw [tlen hm] at ht
  by_cases h0 : FH.KQ.wT z.P (tor Φp z) m 0 w ev ts = 0
  · rw [h0,zero_mul]; exact zero_le _
  by_cases a : X (tH w ts ev) = 0
  · rw [a,mul_zero]; exact zero_le _
  obtain ⟨mv,cl,d⟩ := incoming_ok hd hm ht h0
  rw [R8.tor_wT _ _ _ _ hd hm _ ht.1]
  refine carry (x:=1) (tor_raw z.P dv hm pf.1 d hp)
    ((mul_one _).le.trans (cut hm dv hu pf r d mv cl htS hp a)) ?_
    (toll_split z.P 0 (cross_data alphabet_all mv ht.2 htS hp)) ?_
  · simpa using r.unit (tH w ts ev)
  rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

def cost (P : Params) (m : ℕ) (τ C e D : ℝ) (I : Finset ι) (B : ι → Box)
    (K : ι → Finset ℕ) : ℝ≥0∞ :=
  er (Real.exp (seamCost m P.ε₀ + pieceCost I B P.ε₀)) *
    (∏ i ∈ I, ceiling P τ C e D (B i) (K i)) * er (Real.exp (∑ i ∈ I, rimFee P 0 (B i)))

set_option maxHeartbeats 500000 in
theorem word (hd : b₀ ∣ m) (hm : 2 ≤ m) (w : Word) (dv : Dv I B (FHG.tbox m m) S)
    (hu : FH.KQ.Sup z Ψ) (pf : PrefixOn z m (Φp z m) D) (r : Schedule m l τ S I B u K X)
    (mx : HM X) (c : Local z.P Ψ m τ C e) :
    J 0 m (FH.HX.Sh.up (incoming z.P (tor Φp z) m X w)) ≤ cost z.P m τ C e D I B K := by
  have a := split hd hm w dv hu pf r
  have meas : ∀ n ev, Measurable fun ts => incoming z.P (tor Φp z) m X w n ts ev :=
    fun n ev => (wT_meas (tor_meas pf.1.toPotOkM) 0 w ev).mul (mx w n ev)
  have h := area_integrate (U:=fun i => ceiling z.P τ C e D (B i) (K i)) dv a meas
    (fun _ _ => local_mm hu.2)
    (fun _ i hi => ceiling_le hu.2 c (r.dom i hi) r.spaced (r.live i hi))
  rw [tlen hm,show (FHG.tbox m m).t0 = 0 by rfl] at h
  exact h

end Exam
end FH.DT
#print axioms FH.DT.Exam.word

