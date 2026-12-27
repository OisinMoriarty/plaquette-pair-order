/-
Move the crossing data and the entire integrated fibre. Unit time shifts preserve the chosen gap budget.
-/
import FH.RS16_Moving
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

open FH.KQ
theorem move_atom (r : Tr o j Q U) (e : FreeEvent) :
    faceU U true (shE o e) = R3.umap (R3.eAdd o) (faceU Q true e) := by
  cases e with
  | pin => rfl
  | move x hor p q p' q' =>
    have z : (x.1+o.1,x.2+o.2) ∈ U.sites ↔ x ∈ Q.sites := r.mem x
    rw [shE,faceU,faceU]
    simp only [decide_eq_true_eq,z,nbr_sh]
    split <;> rfl

theorem move_demands (r : Tr o j Q U) :
    (demands U true (fun i => ts i + j) (fun i => shE o (ev i))).map tm =
      ((demands Q true ts ev).map tm).map (R3.tmap (R3.eAdd o) j) := by
  simp only [demands,List.map_ofFn,Function.comp_def,move_atom r]
  rfl

theorem move_cross (r : Tr o j Q U) (m : FHGR.CrossEv Q e) :
    FHGR.CrossEv U (shE o e) := by
  cases e with
  | pin => contradiction
  | move x hor _ _ _ _ =>
    have z (x : Site) : (x.1+o.1,x.2+o.2) ∈ U.sites ↔ x ∈ Q.sites := r.mem x
    rw [shE,FHGR.CrossEv,nbr_sh,z,z]
    exact m

theorem move_charge (P : Params) (β : Fin 3 → ℝ) (o : Site) (ev : Fin n → FreeEvent) :
    charge P β U (fun i => shE o (ev i)) = charge P β Q ev := by
  have h1 : ∀ hor : Bool, ∀ i, (match shE o (ev i) with | .move _ k p _ p' _ => if k = hor then ((p.n - p'.n : ℤ) : ℝ) else 0 | .pin .. => 0) =
      match ev i with | .move _ k p _ p' _ => if k = hor then ((p.n - p'.n : ℤ) : ℝ) else 0 | .pin .. => 0 :=
    fun hor i => by cases ev i <;> rfl
  have c0 : current P U (fun i => shE o (ev i)) 0 0 = current P Q ev 0 0 :=
    Finset.sum_congr (show (Finset.univ : Finset (Fin n)) = Finset.univ from rfl) (fun i _ => h1 true i)
  have c1 : current P U (fun i => shE o (ev i)) 0 1 = current P Q ev 0 1 :=
    Finset.sum_congr (show (Finset.univ : Finset (Fin n)) = Finset.univ from rfl) (fun i _ => h1 false i)
  simp only [charge,amp_sh,c0,c1]

theorem moving_fixed (hP : PotOk P Φ) (e1 : Even o.1) (e2 : Even o.2) (r : Tr o j Q U) :
    Fixed P z₀ β Φ Q w v D Cq Ce ≤ Fixed P z₀ β Φ U (moveWord o w) (moveWord o v) D Cq Ce := by
  unfold Fixed
  refine ENNReal.tsum_le_tsum (fun n => ?_)
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin n)) (shEq o)).tsum_eq
    (fun ev : Fin n → FreeEvent => ∫⁻ ts in simplex U n,
      if (∀ i, FHGR.CrossEv U (ev i)) ∧ Budget D Cq Ce (List.ofFn ts)
      then charge P β U ev * kernel P z₀ β (PhiOpen Φ U) U (moveWord o w) (moveWord o v)
        ((demands U true ts ev).map tm) else 0)]
  refine ENNReal.tsum_le_tsum (fun ev => ?_)
  have m1 : ∀ Q : Box, MeasurableSet (simplex Q n) := fun Q => Sx_meas Q.t0 Q.t1 n
  rw [← lintegral_indicator (m1 _), ← lintegral_indicator (m1 _)]
  conv_rhs => rw [← lintegral_add_right_eq_self _ (fun _ : Fin n => (j : ℝ))]
  refine lintegral_mono (fun ts => ?_)
  by_cases a : ts ∈ simplex Q n
  · have hs : (ts + fun _ => (j:ℝ)) ∈ simplex U n := by
      refine ⟨fun i k h => add_lt_add_right (a.1 h) _,fun i => ?_⟩
      rw [r.t0,r.t1,Pi.add_apply]
      exact ⟨add_lt_add_right (a.2 i).1 _,add_lt_add_right (a.2 i).2 _⟩
    rw [Set.indicator_of_mem a, Set.indicator_of_mem hs]
    beta_reduce
    split
    · rename_i h
      have hm := h.2.add (j:ℝ)
      rw [List.map_ofFn] at hm
      split
      · change _ ≤ charge P β U (fun i => shE o (ev i)) *
          kernel P z₀ β (PhiOpen Φ U) U (moveWord o w) (moveWord o v)
            ((demands U true (fun i => ts i + j) (fun i => shE o (ev i))).map tm)
        rw [move_charge (Q:=Q),move_demands r,moving_kernel _ _ hP e1 e2 r]
      · rename_i zz
        exact (zz ⟨fun i => move_cross r (h.1 i),hm⟩).elim
    exact zero_le _
  rw [Set.indicator_of_notMem a];exact zero_le _
#print axioms moving_fixed
end FH.RS16
