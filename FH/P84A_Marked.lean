/-
Identify primary and opened marked paths with the actual THist in the periodic integral.
-/
import FH.P84A_OrbitMass
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {a b c t s u : ℝ}
  {k m : ℤ} {p q : Timed}

open FH.DT
variable {i i' j : PA.KT d}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

def recordT (d J : ℕ) (G : FHG.Graph) (i : PA.KT d) (ts : Fin n → ℝ)
    (ev : Fin n → FreeEvent) : FHG.THist :=
  ⟨d,J,perW i,G,⟨n,ts,ev⟩⟩

theorem rec_base (d J : ℕ) (G : FHG.Graph) (i : PA.KT d)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    (recordT d J G i ts ev).base = base G (lst ts ev) := by
  rw [base,lst,List.map_ofFn]
  rfl

theorem rec_lift (d J : ℕ) (G : FHG.Graph) (i : PA.KT d)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    (recordT d J G i ts ev).lift = liftH d J (perW i) (base G (lst ts ev)) := by
  rw [THist.lift,rec_base]
  rfl

theorem rec_acts (h : Based d J G) (i : PA.KT d)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    (recordT d J G i ts ev).acts = primary d (base G (lst ts ev)) := by
  rw [h.primary,acts_lst]
  rfl

theorem rec_occ (h : Based d J G) (i : PA.KT d)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    (recordT d J G i ts ev).occ = occupied d J (base G (lst ts ev)) i := by
  rw [THist.occ,rec_acts h]
  rfl

theorem primary_run (hd : 0 < d) (T : List Timed) (i : PA.KT d) :
    (∃ v, run (primary d T) (perW i) = some v ∧ ∀ x ∈ sites d, v x = perW i x) ↔
      run (primary d T) (perW i) = some (perW i) := by
  refine ⟨?_,fun h => ⟨_,h,fun _ _ => rfl⟩⟩
  rintro ⟨v,r,k⟩
  refine (run_iff _ _ _).mpr (fun x => ?_)
  by_cases hx : x ∈ sites d
  · exact ((run_iff _ _ _).mp r x).trans (congrArg some (k x hx))
  rw [primary_out hd hx]
  rfl

theorem legal_list (d : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    legal d (lst ts ev) ↔ ∀ i, okT d (ev i) :=
  lst_forall (p:=fun y => okT d y.2)

theorem rec_valid (hd : 0 < d) (h : Based d J G) (i : PA.KT d)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    ((∀ z, okT d (ev z)) ∧
        ∃ v, run (recordT d J G i ts ev).acts (perW i) = some v ∧
          ∀ x ∈ sites d, v x = perW i x) ↔
      legal d (lst ts ev) ∧
        run (primary d (base G (lst ts ev))) (perW i) = some (perW i) := by
  rw [rec_acts h,primary_run hd,legal_list]

theorem rec_rotation (h : Based d J G) (p : Place d J V)
    (g : Regular d J (base G (lst ts ev))) (i : PA.KT d)
    (r : ∃ v, run (recordT d J G i ts ev).acts (perW i) = some v ∧
        ∀ x ∈ sites d, v x = perW i x) :
    let T := base G (lst ts ev)
    let j := endIndex d J V T i
    run (opening d J V T) (perW j) = some (perW j) ∧
      (recordT d J G i ts ev).occ = occupation p.frame (perW j) (opening d J V T) ∧
      ∀ x ∈ p.frame.sites, ∀ t, V.t0 ≤ t → t ≤ V.t0 + J →
      wordAt (perW j) (opening d J V T) t x =
        wordAt (perW i) (recordT d J G i ts ev).acts (reduceTime J t) (redT d x) := by
  rw [rec_acts h,primary_run p.pos] at r
  have k : Indexed d J V (base G (lst ts ev)) i _ :=
    ⟨r,(rfl : endIndex d J V (base G (lst ts ev)) i = _)⟩
  dsimp only
  rw [rec_occ h,rec_acts h]
  exact ⟨k.forward p g,(k.occ p g).symm,fun _ hx _ a b => k.current p g hx ⟨a,b⟩⟩

#print axioms rec_lift
#print axioms rec_acts
#print axioms rec_occ
#print axioms primary_run
#print axioms rec_valid
#print axioms rec_rotation
end FH.P84A
