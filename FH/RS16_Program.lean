/-
G.16. Prepare the exterior half of each prescribed boundary move in its preceding gap. The final gap costs nothing.
-/
import FH.RS16_Close
import FH.R7_Prog
import FH.HX_WS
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

def Ready (R : Finset Site) (req : List (ℝ × Unit1)) : Prop :=
  ∀ q ∈ req, q.2.x ∈ R ∧ ∃ x ∈ R, adj q.2.x x

theorem attend (h : Ready R req) (w : Word) :
    ∃ v L r, r.map Prod.fst = req.map tm ∧ (go L w).bind (goA r) = some v ∧
      (∀ e ∈ evs L r, e.ok R) ∧ Szt 5 0 L r := by
  induction req generalizing w with
  | nil => exact ⟨w,[],[],rfl,rfl,by simp [evs],le_rfl⟩
  | cons q l ih =>
    obtain ⟨hx,y,hy,a⟩ := h _ List.mem_cons_self
    obtain ⟨j,M,bM,sM,_,goM⟩ := put hx hy a w q.2.a
    have e : (set2 w q.2.x q.2.a y j) q.2.x = q.2.a := by
      rw [set2,Function.update_of_ne (adj_ne a),Function.update_self]
    let w' := Function.update (set2 w q.2.x q.2.a y j) q.2.x q.2.a'
    obtain ⟨v,L,r,hr,hrun,hok,hsz⟩ := ih (fun z hz => h _ (List.mem_cons_of_mem q hz)) w'
    refine ⟨v,M,(tm q,L)::r,by simp [hr],?_,?_,sM,hsz⟩
    · rw [goM]
      simp only [goA, tm, Option.bind_some,runUnits,Unit1.app,e,if_true]
      exact hrun
    · rw [evs_cons]
      exact fun f hf => (List.mem_append.mp hf).elim (bM f) (hok f)

theorem inc_of {r : List (Timed × List FreeEvent)}
    (h : (r.map Prod.fst).Pairwise fun x y => x.t < y.t)
    (k : ∀ x ∈ r.map Prod.fst, a < x.t ∧ x.t < b)
    (hab : a < b) : Inc b a r := by
  induction r generalizing a with
  | nil => exact hab
  | cons q l ih =>
    rw [List.map_cons,List.pairwise_cons] at h
    obtain ⟨h₁,h₂⟩ := k _ (List.mem_cons_self)
    exact ⟨h₁,ih h.2 (fun z hz => ⟨h.1 z hz,(k z (List.mem_cons_of_mem _ hz)).2⟩) h₂⟩

def Rate (P : Params) (n : ℕ) : ℝ := Real.log (max 1 (2 / P.τ)) + Real.log (n + 1)
theorem rate_nonneg (P : Params) (n : ℕ) : 0 ≤ Rate P n :=
  add_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_nonneg (by simp))

theorem rate_mono (P : Params) (hn : n ≤ k) : Rate P n ≤ Rate P k :=
  by
    unfold Rate
    exact add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1))
#print axioms attend
end FH.RS16
