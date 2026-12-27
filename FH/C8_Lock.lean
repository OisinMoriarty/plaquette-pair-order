/-
Assigned words on flexible seams need not equal the preliminary words used in balancing. The charge on each pinned plane is unchanged.
-/
import FH.C8_Regular
import FH.SH_BPlan
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
open FH.QG.SH.B (diff)
variable {G : Type} [AddCommGroup G] {e : Letter → G}
open FH.QG.SH.B (plane side)
variable {F : Fin 3 → N3 → G} {z : Fin 3}
variable {M ε δ A : ℝ}
variable {N : Fin 3 → N3 → ℤ} {Np : Fin 3 → N3 → ZMod 2}
variable {W₁ : ℝ → Word} {Cm Csep : ℝ} {anc : N3 → Face → ℝ}
open FH.QG.SH.B (Port)

theorem quiet (W : Box) (k : ℕ) (u : N3) : Moves k u W [] := by simp [Moves,hv]

namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g


theorem locked_word (hu : u ∈ skin (2^k)) (h₀ : Ends Q C lam d W₀)
    (h₁ : Ends Q C lam d W₁) (hm : Moves k u Wo E)
    (hf : ¬ Loose k u f) (ht : f.temporal = true) (hx : x ∈ (Wo).sites) :
    QF.wf f (layer Wo rr W₁ E) x = QF.wf f (blank Wo rr W₀) x := by
  rcases which_face g.enough hu f with h|h|h
  · have a := g.copies hu h₀ h (quiet Wo k u)
    have b := g.copies hu h₁ h hm
    exact (b.time ht x hx).trans (a.time ht x hx).symm
  · have a := g.reads (quiet Wo k u) h h₀
    have b := g.reads hm h h₁
    cases f <;> try contradiction
    · exact (b.lo rfl x hx).trans (a.lo rfl x hx).symm
    · exact (b.hi rfl x hx).trans (a.hi rfl x hx).symm
  · exact (hf h).elim

theorem locked (hu : u ∈ skin (2^k)) (h₀ : Ends Q C lam d W₀)
    (h₁ : Ends Q C lam d W₁) (hm : Moves k u Wo E) (hf : ¬ Loose k u f) (e : Letter → G) :
    amount e Wo (layer Wo rr W₁ E) f = table e Q V k rr W₀ (axis f) (plane u f) := by
  rw [← g.value hu f,amount,amount]
  by_cases ht : f.temporal = true
  · rw [if_pos ht,if_pos ht]
    exact sum_congr rfl fun x hx => congrArg e (g.locked_word hu h₀ h₁ hm hf ht hx)
  · rw [if_neg ht,if_neg ht,blank,hm.side hf,(quiet Wo k u).side hf]

theorem balanced (hu : u ∈ skin (2^k)) (h₀ : Ends Q C lam d W₀)
    (h₁ : Ends Q C lam d W₁) (hm : Moves k u Wo E) (h : Tables P Q V k rr W₀ A N Np)
    (hf : ∀ f, Loose k u f → Port Pal P Wo (layer Wo rr W₁ E) u f (anc u f) N Np) :
    netCount Wo (layer Wo rr W₁ E) = 0 ∧ netParity Wo (layer Wo rr W₁ E) = 0 := by
  have hv := fun b (hb : b ∈ (layer Wo rr W₁ E).acts) => g.layer_lat hu hb
  refine ⟨(table_net (e:=Letter.n) hv ?_).trans (h.net u hu),
    (table_net (e:=Letter.par) hv ?_).trans (h.par u hu)⟩
  · intro f
    by_cases m : Loose k u f
    · exact (hf f m).n
    · exact (g.locked hu h₀ h₁ hm m _).trans (h.fixed _ _ m).symm
  · intro f
    by_cases m : Loose k u f
    · exact (hf f m).p
    · exact (g.locked hu h₀ h₁ hm m _).trans (h.fixedp _ _ m).symm

end Scene
end FH.C8
#print axioms FH.C8.Scene.balanced

