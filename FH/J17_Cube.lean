/- A box at the origin can use the marked insertion estimate.
   Open kernels do not read the phase or action kind. -/
import FH.J17_Mark
import FH.J12_Plot
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J17
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}


lemma can (q : FH.J12.Exact Q) (e : (m:ℝ) = Q.s) (hm : 0 < m) :
    Q = { FHG.tbox m m with ph := Q.ph } := by
  have a := q.s1.trans e.symm
  have b := q.s2.trans e.symm
  have d := q.s3.trans e.symm
  have i : Q.L1 = m := by exact_mod_cast a
  have j : Q.L2 = m := by exact_mod_cast b
  have x := q.x;have y := q.y;have t := q.t
  cases Q
  simp only at *
  simp [FHG.tbox,x,y,t,i,j,d,e,hm]

theorem mark_cube (sup : FH.KQ.Sup S Φ) (hm : 0 < m)
    (q : FH.J12.Exact Q) (e : (m:ℝ) = Q.s) (k : KBound S.P m Φ U)
    (hl : Unrestricted 16 Q lam) (w : ∀ n ev, Measurable fun ts => W n ts ev)
    (sel : Witness Q f W) :
    hist S 0 Q lam f ≤ er (Real.exp (cost S.P m U)) * bill m (rate S.P m) W := by
  let lam' : Record := ⟨lam.wlo,lam.whi,lam.acts.map fun a => {a with kind := .half}⟩
  have t : lam'.timed = lam.timed := by
    unfold lam' Record.timed
    rw [List.map_map];rfl
  rw [can q e hm] at hl sel ⊢
  have h : Unrestr (FHG.tbox m m) lam' := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨rfl,hl b hb⟩
  have p := mark sup hm k h w sel
  rw [hist,t] at p
  exact p

end FH.J17
#print axioms FH.J17.mark_cube
