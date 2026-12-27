/- The mean cost of changing the normal coordinate by r. -/
import FH.J26_Gap
import FH.J26_Tri
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J26
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}


lemma slab (s : J23.Frame P₀ c S Q a b lam C k cp U)
    (hd : 16 < floorSize Q.s k/4)
    (hr : 1 ≤ r) (hrd : r ≤ Q.s) (hrn : r ≤ N) (inE : In Q k cp o E)
    (h : Narrow E i₀ r Q.s) :
    Diff S b Q lam k cp o (side E i₀ false) (side E i₀ true)
      (8*Q.s*fee U a Q.s S.P.σ N) := by
  obtain ⟨Φ,hs⟩ := s.rep
  let x := 2 * Q.s * fee U a Q.s S.P.σ N
  have d := zero_lt_one.trans_le s.size
  have f := fee_nonneg (σ:=S.P.σ) s.up s.ap d ((zero_lt_one.trans_le hr).trans_le hrn)
  have xp : 0 ≤ x := by unfold x; positivity
  have aux (i : Fin 3) (u : i₀ ≠ i) :
      Diff S b Q lam k cp o (side E i false) (side E i true) (2*x) :=
    opposed hs xp (narrow_side s hr hrd hrn inE h u) (narrow_side s hr hrd hrn inE h u)
  have h₁ := aux (i₀+1) (by omega)
  have h₂ := aux (i₀+2) (by omega)
  refine (J12.Cost.add h₁ h₂ hs (fun _ _ _ => gap_meas _ _ _ _ _)).mono ?_ ?_
  · intro i t ht
    let B := box E (plot Q k cp o i t) h.dt
    have cl := J24.wall s.wall s.cube (inE i t ht) hd h.dt
    refine J24.mono (F:={B.t0,B.t1}) (by exact Set.toFinite _ |>.countable)
      (fun ℓ ok avoid => transverse i₀ h.dt cl ?_ (ok.use B ?_) S.P)
    · exact fun y hy e => avoid y hy (Or.inl e)
    · exact fun y hy e => avoid y hy (Or.inr e)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by unfold x; linarith)

end FH.J26
#print axioms FH.J26.slab
