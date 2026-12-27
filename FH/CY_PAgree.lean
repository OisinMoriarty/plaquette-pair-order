/-
Agreement on the entire requested support after separating clocks of unseen sites.
-/
import FH.CY_PSite
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

theorem lag_tv (X : Finset Cell) (g : ℝ) (l : List Timed) (z : Cell) (m : z ∈ X) :
    TV (l.map (lag X g)) z.1 = TV l z.1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change UV _ _ ++ TV _ _ = UV _ _ ++ TV _ _
    rw [ih]
    by_cases e : Pointed X a
    · simp [lag,e]
    have h : a.us.filter (fun u => decide (u.x = z.1)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun u hu k => e ?_
      exact ⟨u,hu,z.2,(of_decide_eq_true k).symm ▸ m⟩
    simp only [UV,lag,h,List.map_nil]

theorem Space.agree (p : Space H.acts g) (so : H.acts.Pairwise fun a b => a.t ≤ b.t)
    (n : Nice H) (e : l'.Perm (H.acts.map (lag X g))) :
    (∃ v, run (chron l') H.w = some v) ∧ AgreeOn X H ⟨H.w,chron l'⟩ := by
  have o : ∀ x, One (H.acts.map (lag X g)) x := by
    intro x a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact n.one x b hb
  have k := fun x => (p.ordered so (n.dst x) X).sorted (o x) e
  obtain ⟨v,r⟩ := (run_some_iff _ _).mpr n.rn
  have s := (run_iff _ _ v).mp ((lag_run X g H.acts H.w).trans r)
  have t : ∀ x, chain (TV (chron l') x) (H.w x) = some (v x) := by
    intro x
    rw [(k x).2.2]
    exact s x
  refine ⟨⟨v,(run_iff _ _ _).mpr t⟩,FH.R4.agree n ?_ ?_⟩
  · exact ⟨fun x => (k x).1,fun x => (k x).2.1,
      fun x => by rw [(k x).2.2]; exact (p.ordered so (n.dst x) X).srt (o x),
      fun x => ⟨v x,t x⟩⟩
  intro z hz
  exact ⟨rfl,fun q => by
    change q ∈ _ ↔ q ∈ TV (chron l') z.1
    rw [(k z.1).2.2,lag_tv _ _ _ _ hz]⟩

#print axioms Space.agree
end FH.CY
