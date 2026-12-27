/- The exposed record is well formed. Its clock is the sublist of
   actual crossing times, with no extra wall actions. -/
import FH.J15_Count
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J15
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f)
variable {L : ℕ} {x : ℤ} {e : FreeEvent}

open FH.HX.Cu.J9

lemma one_move : ∀ a b a' b' : Letter, ordMove a b a' b' = true → |a'.n-a.n| = 1 := by decide

lemma wf (h : Moves Q ℓ) (B : Box) (lam : Record) : WellFormed B (read B lam ℓ) := by
  intro y hy
  obtain ⟨e,he,m⟩ := List.mem_flatMap.1 (show y ∈ hv B ℓ from hy)
  have c : Kc B e.1 e.2 := List.ne_nil_of_mem m
  obtain ⟨i,u,f,leg,-,eq⟩ := mark_one c (h e he).1
  rw [eq,List.mem_singleton] at m
  subst y
  obtain ⟨ft,site,-,-,depth,-,ord⟩ := leg
  exact ⟨site,c.cross.1.1,c.cross.1.2,fun _ => ⟨ft,one_move _ _ _ _ ord⟩,fun _ => by
    cases f <;> simp [J10.half,faceFoot,Face.temporal,faceDepth] at ft depth ⊢ <;>
      first | exact_mod_cast (sub_eq_zero.1 depth) | exact_mod_cast (sub_eq_zero.1 depth).symm⟩

lemma times (h : Moves Q ℓ) (B : Box) (lam : Record) :
    (read B lam ℓ).clock = (cross B ℓ).map Prod.fst := by
  unfold J10.read Record.clock
  change ((hv B ℓ).filter (fun a => decide (a.kind ≠ .added))).map Action.t = _
  induction ℓ with
  | nil => simp [hv,cross]
  | cons y ℓ ih =>
    have hi := ih (fun a ha => h a (List.mem_cons_of_mem y ha))
    by_cases c : Kc B y.1 y.2
    · obtain ⟨i,u,f,-,-,eq⟩ := mark_one c (h y List.mem_cons_self).1
      simp only [hv,List.flatMap_cons,eq,List.singleton_append,cross,List.filter_cons,
        decide_eq_true_eq,if_pos c,J10.half] at *
      simpa using hi
    · have e : hv1 B y = [] := not_not.1 c
      simp only [hv,List.flatMap_cons,e,List.nil_append,cross,List.filter_cons,
        decide_eq_true_eq,if_neg c] at *
      exact hi

lemma ordered (h : Moves Q ℓ) (s : Srt ℓ) (B : Box) (lam : Record) :
    (read B lam ℓ).clock.Pairwise (· < ·) := by
  rw [times h,List.pairwise_map]
  exact s.filter _

end FH.J15
#print axioms FH.J15.wf
#print axioms FH.J15.ordered
