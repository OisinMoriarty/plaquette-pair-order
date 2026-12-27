/-
  The count at one site as a weighted sum of past actions. Averaging a unit interval replaces each step by its exact overlap.
-/
import FH.SH_HCenter
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}

def validPath (H : Observer) (fl : FreeList) :=
  ∃ w, run (logbook (H.hist fl)) H.lam.wlo = some w

def impact (x : Site) (κ : ℝ → ℝ) (t : Timed) := (FH.B.siteDn x t:ℝ) * κ t.t

def record (x : Site) (κ : ℝ → ℝ) (l : List Timed) := (l.map (impact x κ)).sum

def beginAt (H : Observer) (x : Site) := ((H.lam.wlo x).n:ℝ) - H.P.ν

theorem record_sub (x : Site) (κ ψ : ℝ → ℝ) (l : List Timed) :
    record x κ l - record x ψ l = record x (fun t => κ t - ψ t) l := by
  induction l with
  | nil => simp [record]
  | cons t l ih =>
    simp only [record,List.map_cons,List.sum_cons] at *
    unfold impact at *
    rw [mul_sub];linarith

theorem record_eq (h : validPath H fl) (x : Site) (s : ℝ) :
    (((H.hist fl).word s x).n:ℝ)-H.P.ν =
      beginAt H x + record x (past s) (logbook (H.hist fl)) := by
  obtain ⟨w,hw⟩ := h
  have h₁ := FH.B.wordAt_site (l:=logbook (H.hist fl)) (R4.chron_le _) hw x s
  change ((wordAt H.lam.wlo (logbook (H.hist fl)) s x).n:ℝ)-H.P.ν = _
  rw [h₁]
  have h₂ : (Int.cast ∘ fun a : Timed => if a.t ≤ s then FH.B.siteDn x a else 0) = impact x (past s) := by
    funext a
    simp only [Function.comp_apply,impact,past]
    split <;> simp
  rw [Int.cast_add,Int.cast_list_sum,List.map_map,h₂,record,beginAt]
  ring

theorem record_int (x : Site) (s : ℝ) (l : List Timed) :
    IntervalIntegrable (fun t => record x (past t) l) volume s (s+1) ∧
    (∫ t in s..s+1, record x (past t) l) = record x (ramp s) l := by
  induction l with
  | nil => simp [record]
  | cons t l ih =>
    have e (κ : ℝ → ℝ) : record x κ (t::l) =
        (FH.B.siteDn x t:ℝ)*κ t.t + record x κ l := by simp [record,impact]
    simp only [e]
    have hi := (past_int s (s+1) t.t).const_mul (FH.B.siteDn x t:ℝ)
    exact ⟨hi.add ih.1,by rw [intervalIntegral.integral_add hi ih.1,
      intervalIntegral.integral_const_mul,int_ramp,ih.2]⟩

theorem int_word (h : validPath H fl) (x : Site) (s : ℝ) :
    (∫ t in s..s+1, ((((H.hist fl).word t x).n:ℝ)-H.P.ν)) =
      beginAt H x + record x (ramp s) (logbook (H.hist fl)) := by
  obtain ⟨hi,he⟩ := record_int x s (logbook (H.hist fl))
  simp only [record_eq h]
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,he,intervalIntegral.integral_const,
    add_sub_cancel_left,one_smul]

#print axioms int_word
#print axioms record_eq
end FH.QG.SH.MF.Tr
