/-
  Constant cells use the D-state pressure. Refinements use the exact cut, including graph-free cells with arbitrary noninteger time faces.
-/
import FH.SH_JEnv
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}
variable {Φ : MPot}
variable {α ε A J L : ℝ}

open FH.F8
variable {F : Tilt Graph.empty} {rk : RankRule} {w : ℝ} {ι : Type}

variable {u : ℕ}
structure Test (F : Tilt Graph.empty) : Prop where
  adds : AddVert F
  borel : IsMeas F
  cost : Ceiling F 4
  jumps : ∀ y : Ev, ∀ Q : Box, y.2.ok Q.sites → F.mv y ≤ 1

theorem Env.flat (h : Env P₀ c S Φ D Cp rk) (ht : Flat S.P F Q b)
    (hw : 1 ≤ w) (hd : w ≤ D) (hu : Large Q w) (hb : n3 b ≤ 1) :
    Budget rk (trial S Φ D) F Q
      ((S.P.p + Cp * (aR S.P D ^ 2 + n3 b ^ 2 + w ^ (-1+S.P.σ))) * Q.vol) := by
  intro lam hL
  have hp : plain lam := fun a ha => (hL a ha).1
  rw [Flat.eq (c:=trial S Φ D) ht, fixed_mass _ _ _ _ hp]
  change Zw rk S.P (trial S Φ D).g b Φ .open_ Q lam Graph.empty ⊤ [] (fun _ => 1) ≤ _
  rw [trial_free h.rep _ _ _ _ hp]
  have he : weigh Q (density S b Q lam) (fun _ => 1) = hist S b Q lam (fun _ => 1) := rfl
  rw [he,J9.hist_one]
  exact h.press w hw hd b hb Q hu lam (fun a ha => (hL _ ha).2)

theorem Env.split (h : Env P₀ c S Φ D Cp rk) (ht : Test F)
    (p : Panel Q u) {x : Ix → ℝ} (hx : ∀ i ∈ p.I, Budget rk (trial S Φ D) F (p.B i) (x i)) :
    Budget rk (trial S Φ D) F Q (toll S.P * (Q.vol/u) + ∑ i ∈ p.I, x i) := by
  intro lam hw
  have hv := volume_nn Q
  have hp := packC_nn S.P
  have hr : Retain p.I p.B [] (fun _ => []) (4 * packC S.P * (Q.vol/u)) := by
    constructor
    · simp
    · simp
    · simp [MF.premium]; positivity
  refine (MF.cut (c:=trial S Φ D) (E:=.open_) h.meas p.dv h.pot trivial hw ht.adds ht.borel
    (fun e => Fin.elim0 e) hr (fun y _ _ he => ht.jumps _ Q he) p.crosses
    (U:=fun i => er (Real.exp (x i))) (fun i hi => hx i hi)).trans ?_
  rw [← ex_sum,er_exp]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (add_le_add_right (p.fee (trial S Φ D) h.pot.small) _))

#print axioms Env.flat
#print axioms Env.split
end FH.QG.SH.Avg
