/-
The fixed action sum in the shell is the outer sum less the inner one. Use paired actions in the original order, with arbitrary multiplicity.
-/
import FH.C8_Telescope
import FH.C8_Pinned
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

def net (e : Letter → G) (W : Box) (r : Record) :=
  (∑ x ∈ W.sites, e (r.whi x)) - (∑ x ∈ W.sites, e (r.wlo x)) - (r.acts.map (diff e)).sum

theorem exchange (he : ∀ b b', Dual b b' → diff e b = -diff e b')
    (h : List.Forall₂ Dual L L') :
    (L.map (diff e)).sum = -(L'.map (diff e)).sum := by
  induction h with
  | nil => simp
  | cons hh _ ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,he _ _ hh,ih,neg_add]

theorem flow_eq (hi : ∀ x ∈ W.sites, W₀ W.t1 x = r.whi x)
    (lo : ∀ x ∈ W.sites, W₀ W.t0 x = r.wlo x) (h : net e W r = 0) :
    flow e W₀ W = (r.acts.map (diff e)).sum := by
  rw [← sub_eq_zero]
  convert h using 1
  unfold flow net
  exact congrArg (· - _) (congrArg₂ (· - ·)
    (sum_congr rfl fun x hx => congrArg e (hi x hx)) (sum_congr rfl fun x hx => congrArg e (lo x hx)))

namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g


theorem inherited_in (hm : b ∈ (rr).acts) :
    (inB Q b ∧ b.t ∉ Sm3 (grid Q V k)) ∧ ¬ inB C b := by
  rcases List.mem_append.mp hm with hm|hm
  · obtain ⟨m,i,j,_⟩ := g.reg.wf _ hm
    exact ⟨⟨⟨m,i,j⟩,g.avoid _ hm⟩,g.toFit.old_out g.reg _ hm⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
  have h := g.hd i
  have t := times g.hr.2.2.2.wf i
  exact ⟨⟨⟨g.toFit.out_mem h,g.toFit.tight.2.2.1.trans t.1,t.2.trans g.toFit.tight.2.2.2⟩,
    g.toMesh.axis g.hr i⟩,fun h' => h.out h'.1⟩

theorem old_sum (F : Action → G) :
    ∑ u ∈ skin (2^k), ((old (cell Q V k u) rr).map F).sum =
      ((rr).acts.map F).sum := by
  have n : old C rr = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    exact (g.inherited_in (mem_old.mp hb).1).2 (mem_old.mp hb).2
  have h := acts_sum g.toFit.layout.D (rr).acts F fun b hb => (g.inherited_in hb).1
  rw [Fintype.sum_option] at h
  change ((old C rr).map F).sum + (∑ i : Jx k,
    ((old (cell Q V k (ix _ i)) rr).map F).sum) = _ at h
  rw [n,List.map_nil,List.sum_nil,zero_add] at h
  exact (ix_sum (fun u => ((old (cell Q V k u) rr).map F).sum) (2^k)).symm.trans h

theorem end_sum (w : ℝ → Word) (e : Letter → G) :
    ∑ u ∈ skin (2^k), flow e w (cell Q V k u) = flow e w Q - flow e w C := by
  have h := flow_sum g.toFit.layout e w
  rw [Fintype.sum_option] at h
  exact (ix_sum (fun u => flow e w (cell Q V k u)) (2^k)).symm.trans (eq_sub_of_add_eq' h)

end Scene
end FH.C8
#print axioms FH.C8.Scene.old_sum
