/-
Split the exponential moment of the open history statistic. The toll covers only actual moves crossing a spatial cut.
-/
import FH.DT_FreePath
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


namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}


def Seen (F : List Ev → ℝ) :=
  ∀ n (ev : Fin n → FreeEvent), Measurable (fun ts => F (lst ts ev))

def functional (z : State) (b : V3_D) (Q : Box) (lam : Record)
    (H : List Ev → ℝ≥0∞) : Raw := fun _ ts ev =>
  weight z.P 0 b (PhiOn z.Φ Q .open_) Q lam.wlo lam.whi lam.timed ts ev * H (lst ts ev)

def moment (τ : ℝ) (F : List Ev → ℝ) (ℓ : List Ev) :=
  er (Real.exp (net τ * F ℓ))

theorem seen_moment (hs : FH.KQ.Sup z Φ) (f : Seen F) :
    ∀ n ev, Measurable fun ts => functional z b Q lam (moment τ F) n ts ev := by
  intro n ev
  unfold functional moment
  rw [hs.1]
  exact (FH.P.weight_meas hs.2.toPotOkM z.P 0 b Q .open_ lam.wlo lam.whi lam.timed ev).mul
    (ENNReal.measurable_ofReal.comp ((measurable_const.mul (f n ev)).exp))

set_option maxHeartbeats 400000 in
theorem split (p : Parent m Q) (hm : 2 ≤ m)
    (d : Dv I B (FHG.tbox m m) S) (hs : FH.KQ.Sup z Φ) (wall : Unrestricted 16 Q lam)
    (n : blind m τ u l ⊆ S) (g : 0 ≤ net τ) (f : Counted I B lam u l F) :
    Split (FHG.tbox m m) S I B (functional z 0 Q lam (moment τ F))
      (er (Real.exp (pieceCost I B z.P.ε₀))) (Partition.toll z.P 0 (alphabet m))
      (localMix z.P Φ τ lam B u l) := by
  intro j ts ev ht htS L hp
  unfold functional moment
  rw [hs.1,weight_wL]
  change openRaw z.P Φ Q lam (lst ts ev) * _ ≤ _
  by_cases h : openRaw z.P Φ Q lam (lst ts ev) = 0
  · rw [h,zero_mul]; exact zero_le _
  rw [tlen hm] at ht
  have a : ∀ j, Mv m (ev j) := fun j =>
    regular_moves p h _ (List.mem_ofFn.2 ⟨j,rfl⟩)
  have j' := cross_data alphabet_all a ht.2 htS hp
  have t := toll_prod z.P 0 (L:=L) (m:=m) (A:=alphabet m)
    (fun y hy => ⟨(j' y hy).1,(j' y hy).2.2.2⟩)
  rw [zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one] at t
  rw [← t]
  refine path p (p.transfer hm d) hs.2 wall n g f (srt_ofFn _ ht.1) ?_ hp h
  intro y hy
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).1 hy
  rw [p.left,p.right]
  exact ⟨(ht.2 i).1,(ht.2 i).2,htS i⟩

end Free
end FH.DT
#print axioms FH.DT.Free.split

