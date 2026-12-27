/- D.17′ with all trace, crowded-cell and immobility costs proved.
   The final input to be supplied is the available D.16 tail and the
   small chronological potential, both at the same starting threshold. -/
import FH.J40_Ready
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J40
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J14 (Sample)
open FH.J23 (Frame)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}
open FHG (RankRule)
variable {rk : RankRule} {X₀ : Fixd} {Cp ν₀ : ℝ}
  {g : ℕ → V3_D → ℝ} {Y : V3_D → ℝ}

open FH.QG.SH.Avg (Patch)
open FH.HX.Sh (ind_t ind_f ind_meas)

variable {E : Patch} {Φ : MPot} {ι : Type} [Fintype ι]
variable {M H X σ τ cμ cP Cb Ca : ℝ}

open FH.DT.Free (ratio ratio_pos drift Certificate density)
open FH.J39 (total)


theorem d17 [FHGR.U.Item3] {C₁ C₂ cper Cq : ℝ} {Ok : State → ℝ → Prop}
    (hν : 0 ≤ cP) (hμ : 0 ≤ c.cμ) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hA : ∀ S s, A.P S s → FH.DT.MarkedP rk X₀ Cp S s)
    (hok : ∀ S D, StateOk P₀ c S → Ok S D → SOk P₀ c S)
    (sn : ∀ R : Run A P₀ c, (∀ n, Ok (R.S n) (R.D n)) →
      ∀ᶠ n in atTop, (∃ Φ, FH.KQ.Sup (R.S n) Φ) ∧ F4.PTie (R.S n).P cP)
    (sm : ∀ R : Run A P₀ c, (∀ n, Ok (R.S n) (R.D n)) →
      ∀ᶠ n in atTop, DT.Mirror.Chron (R.S n).Φ ∧
        (R.S n).P.ε₀ ≤ DT.Inspect.tiny P₀.τ c.cμ cP C)
    (hC : 0 < C) (hf : Bare P₀ c.cμ cP C)
    (hc : 0 < cper) (j16 : K.J16 A P₀ c Ok cper Cq)
    (e : P₀.ζ = 1-P₀.θ₁/2) : FH.X.D_17'c A P₀ c Ok :=
  J38.d17_of_frozen hν hμ h0 h16 p4 hA hok sn hc j16 e
    fun R h _ _ lim _ hcp _ z _ _ => ready h0 h16 hμ p4 (sn R h) (sm R h) hC hf lim hcp z

end FH.J40
#print axioms FH.J40.d17
