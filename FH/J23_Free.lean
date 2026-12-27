/- The open patch bound has been discharged outright. -/
import FH.J23_Law
import FH.SH_JFreeTrace
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}

variable {q : Slot} {U : ℝ}

open FH.HX.Sh (ind_t ind_f ind_le ind_meas)
variable {G : ℕ → V3_D → ℝ} {Y : V3_D → ℝ} {L : ℕ}

open FHG (RankRule)
variable {rk : RankRule} {X : Fixd} {Cp ν₀ : ℝ}

theorem d17_of_coarse [FHGR.U.Item3] {C₁ C₂ cper Cq : ℝ} {Ok : State → ℝ → Prop}
    (hν : 0 ≤ ν₀) (hμ : 0 ≤ c.cμ) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hA : ∀ S s, A.P S s → FH.DT.MarkedP rk X Cp S s)
    (hok : ∀ S D, StateOk P₀ c S → Ok S D → SOk P₀ c S)
    (sn : ∀ R : Run A P₀ c, (∀ n, Ok (R.S n) (R.D n)) →
      ∀ᶠ n in atTop, (∃ Φ, FH.KQ.Sup (R.S n) Φ) ∧ F4.PTie (R.S n).P ν₀)
    (hc : 0 < cper) (j16 : K.J16 A P₀ c Ok cper Cq)
    (sf : Input A P₀ c Ok) : FH.X.D_17'c A P₀ c Ok :=
  J21.d17_of_six_trace hν hμ h0 h16 p4 hA hok sn hc j16
    fun R h g q lim cp hcp dv z v hg k hk ω hw => by
      have s := (sn R h).mono fun _ u => u.1
      obtain ⟨x,y⟩ := sf R h g q lim cp hcp dv z v hg k hk ω hw
      obtain ⟨_,t⟩ := tails hμ h0 h16 p4 s lim hcp hk FH.QG.SH.Avg.free_trace z v hw
      exact surf s hw x y t

end FH.J23
#print axioms FH.J23.d17_of_coarse
