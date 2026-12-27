/-
A clean representative for every torus support with nonzero coefficient, including supports crossing either kind of seam.
-/
import FH.CY_PSeparate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FHG
variable {i k : Fin n} {p q : ℤ × ℤ × ℤ}

theorem liftProject (hd : 2 ≤ d) (e : kap d J (tcells d J) X ≠ 0)
    (D : Dt d J w ts ev) :
    Projectable X (liftH d J w (b0 ts ev)) (screen d) := by
  have k : ∀ a ∈ (liftH d J w (b0 ts ev)).acts, ∃ p i, a = rawE d J ts ev p i := by
    intro a ha
    obtain ⟨p,_,_,i,rfl⟩ := (mem_raw (d:=d) (J:=J) ts ev a).mp ((chron_perm _).mem_iff.mp ha)
    exact ⟨_,_,rfl⟩
  refine ⟨nice_lift hd D,chron_le _,?_,?_⟩
  · intro a ha u
    obtain ⟨p,i,rfl⟩ := k _ ha
    exact raw_full e D u
  intro a ha u b hb v t
  obtain ⟨p,i,rfl⟩ := k _ ha
  obtain ⟨q,j,rfl⟩ := k _ hb
  exact raw_same hd e D u v t

theorem liftClean (hd : 2 ≤ d) (e : kap d J (tcells d J) X ≠ 0)
    (D : Dt d J w ts ev) (f : ¬FH.PA.pinIn X (liftH d J w (b0 ts ev))) :
    ∃ H : History, AgreeOn X (liftH d J w (b0 ts ev)) H ∧ Clean X H [] :=
  (liftProject hd e D).clean f

#print axioms liftClean
end FH.CY
