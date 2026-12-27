/-
  A field constant on the local box realizes the constant-field tilt on all its full events and edges.
-/
import FH.SH_YGeometry
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}

theorem EqualOn.edgeWire {v d : Node} (h : EqualOn β Q b) (hv : v.In Q) (hd : d.In Q) :
    edgeWire β v d = (d.time-v.time) * b 2 := by
  have one {x : Site} {y z : ℝ} (hx : x ∈ Q.sites)
      (hy : Q.t0 < y ∧ y < Q.t1) (hz : Q.t0 < z ∧ z < Q.t1) :
      (∫ s in y..z, β x s 2) = (z-y) * b 2 := by
    rw [intervalIntegral.integral_congr (g:=fun _ => b 2) ?_,intervalIntegral.integral_const,smul_eq_mul]
    intro s hs
    change min y z ≤ s ∧ s ≤ max y z at hs
    dsimp only
    rw [h x hx s ((lt_min hy.1 hz.1).trans_le hs.1) (hs.2.trans_lt (max_lt hy.2 hz.2))]
  have hm : Q.t0 < mid v d ∧ mid v d < Q.t1 := by
    unfold mid
    constructor <;> linarith [hv.2.1,hv.2.2,hd.2.1,hd.2.2]
  rw [MF.edgeWire,one hv.1 hv.2 hm,one hd.1 hm hd.2]
  ring

theorem EqualOn.flow (h : EqualOn β Q b) (e : Fin G.E) (he : Full Q G e) :
    flow β G e = displacement G b e := by
  unfold MF.flow edgeFlow displacement
  dsimp only
  rw [h.edgeWire he.1 he.2,h _ (upperEnd_in he.1.1 he.2.1) _
    (by unfold mid; linarith [he.1.2.1,he.2.2.1]) (by unfold mid; linarith [he.1.2.2,he.2.2.2])]

theorem EqualOn.flat (h : EqualOn β Q b) (P : Params) (G : Graph) :
    Flat P (currentField P G β) Q b := by
  refine ⟨fun y ht hu he => ?_,h.flow,h.vert P⟩
  change horizontal β y = _
  rw [horizontal,h _ (anchor_in he) y.1 ht hu]

#print axioms EqualOn.flat
end FH.QG.SH.MF
