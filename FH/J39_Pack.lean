import FH.J39_Where
import FH.J39_Tally
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J39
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


lemma pack (s : DT.Free.Origin m Q) (p : Q.s = m) (h : Unrestricted 16 Q lam)
    (a : E.dir = 2) (b : E.dt = 0) (u : E.Sized r) (z : r ≤ Q.s)
    (x : DT.Free.ratio k * (2:ℝ)^j ≤ r) (hi : 8 ≤ j) (positive : 1 ≤ cp)
    (w : ∀ i : Draw Q.s k cp, E.Inside (plot Q k cp o i θ) Q.s (floorSize Q.s k)) :
    DT.Free.Counted (DT.Free.mesh m j) DT.Oct.Pad.box lam (readTime E θ)
      (nt Q.s k) (DT.Free.tally (signal Q k cp o E lam θ)) :=
  DT.Free.pack (stage:=fun i : Draw Q.s k cp => i.2.2.val)
    (site:=site Q k cp o E j) (group:=fun i => E.sites (plot Q k cp o i θ))
    (inject positive o E j) (fun i => i.2.2.isLt)
    (fun i => found s p h a b u z x hi i (w i)) (fun _ _ y => DT.Squares.alt.mpr y)

lemma expected (S : State) (Q : Box) (lam : Record) (b : V3_D) (f : List Ev → ℝ≥0∞) :
    hist S b Q lam f = DT.Free.expected S b Q lam f := by
  rw [DT.Free.expected,J_up]
  rfl

end FH.J39
#print axioms FH.J39.pack
#print axioms FH.J39.expected
