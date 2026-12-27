/-
Pre-action letters of a successful path at an isolated free action.
-/
import FH.CY_Shift
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.C13 FH.HX.Cu
variable {Y : Finset Cell} {H : History} {A : FHG.Marks}
  {a : Timed} {s t : ℝ} {u : Unit1} {w v : Word} {x y : Site}
  {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres l : List Timed}


def singleAt (l : List Timed) (t : ℝ) := l.Pairwise fun b c => b.t = t → c.t ≠ t

theorem free_single (p : Fits Y A w pres ts ev) (i : Fin n) :
    singleAt (allActs pres ts ev) (ts i) := by
  refine (FH.R4.chron_perm _).symm.pairwise (List.pairwise_append.mpr ⟨?_,?_,?_⟩)
    (fun r h k => r k h)
  · exact List.pairwise_of_forall_mem_list fun b hb _ _ e => (p.fresh i b hb e.symm).elim
  · exact List.pairwise_ofFn.mpr fun _ _ h a b => (p.clock h).ne (a.trans b.symm)
  exact fun b hb _ _ e => (p.fresh i b hb e.symm).elim

theorem run_event {e : FreeEvent} (hr : runUnits e.units w = some v) (hu : u ∈ e.units) :
    w u.x = u.a := by
  cases e with
  | pin x l m =>
    simp only [FreeEvent.units,List.mem_singleton] at hu
    subst u
    simp only [FreeEvent.units,runUnits,Unit1.app] at hr
    split at hr
    · assumption
    contradiction
  | move x o l m l' m' =>
    have ne : nbr x o ≠ x := by obtain ⟨p,q⟩ := x; cases o <;> simp [nbr]
    simp only [FreeEvent.units,runUnits,Unit1.app] at hr
    split at hr
    next e =>
      simp only [Option.bind_some,Function.update_of_ne ne] at hr
      split at hr
      · simp [FreeEvent.units] at hu
        rcases hu with rfl|rfl <;> assumption
      contradiction
    contradiction

theorem before_run (hr : run l w = some v) (hs : So' Timed.t l) (he : singleAt l a.t)
    (ha : a ∈ l) (hu : ∀ w v, runUnits a.us w = some v → w u.x = u.a) :
    ∀ᶠ s in 𝓝[<] a.t, ∃ w', run (l.filter (fun b => decide (b.t ≤ s))) w = some w' ∧ w' u.x = u.a := by
  induction l generalizing w with
  | nil => contradiction
  | cons b l ih =>
    rw [run,Option.bind_eq_some_iff] at hr
    obtain ⟨w',h,h'⟩ := hr
    obtain ⟨le,sl⟩ := List.pairwise_cons.mp hs
    obtain ⟨lt,el⟩ := List.pairwise_cons.mp he
    rcases List.mem_cons.mp ha with rfl|ha
    · filter_upwards [eventually_mem_nhdsWithin] with s hsa
      change s < a.t at hsa
      have hf : (a::l).filter (fun b => decide (b.t ≤ s)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun c hc => ?_
        rw [decide_eq_true_iff]
        rcases List.mem_cons.mp hc with rfl|hc
        · exact not_le.mpr hsa
        exact not_le.mpr (hsa.trans_le (le c hc))
      rw [hf]
      exact ⟨w,rfl,hu _ _ h⟩
    have bl := (le a ha).lt_of_ne (fun e => lt a ha e rfl)
    filter_upwards [ih h' sl el ha,(eventually_gt_nhds bl).filter_mono nhdsWithin_le_nhds]
      with s k sb
    simpa [List.filter_cons,sb.le,run,h] using k

theorem entry (p : Fits Y A w pres ts ev) (i : Fin n) (hu : u ∈ (ev i).units) :
    ∀ᶠ s in 𝓝[<] ts i, wordAt w (allActs pres ts ev) s u.x = u.a := by
  let a : Timed := ⟨ts i,(ev i).units,(ev i).isPin⟩
  have ha : a ∈ allActs pres ts ev := (FH.R4.chron_perm _).mem_iff.mpr
    (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  obtain ⟨v,h⟩ := p.run
  filter_upwards [before_run (u := u) h (chron_so _) (free_single p i) ha
    (fun _ _ r => run_event (e := ev i) r hu)] with s hs
  obtain ⟨z,hz,zx⟩ := hs
  unfold wordAt
  rw [chron_id ((show So' Timed.t (allActs pres ts ev) from chron_so _).filter _),hz]
  exact zx

#print axioms entry
end FH.CY
