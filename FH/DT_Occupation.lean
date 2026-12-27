/-
Local particle change of a regular torus history over one time slot.
-/
import FH.DT_Slot
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

def stamps (m : ℕ) (e : TE) : Timed := ⟨e.1,unitsT m e.2,false⟩
def change (a : Timed) (x : Site) : ℤ := ((UV x a).map fun z => z.2.2.1.n - z.2.1.n).sum

theorem net (l : List Timed) (x : Site) :
    ((TV l x).map fun z => z.2.2.1.n - z.2.1.n).sum = (l.map fun a => change a x).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [show TV (a::l) x = UV x a ++ TV l x from rfl,List.map_append,List.sum_append,ih]
    rfl

theorem word_change (hm : 2 ≤ m) (reg : RegT m (0,0) h) (t : ℝ) (x : Site) :
    (h.2.map fun e => if e.1 ≤ t then change (stamps m e) x else 0).sum =
      (h.word m t x).n - (h.1 x).n := by
  let T := h.timed m
  have pT : T.Perm (h.2.map (stamps m)) := chron_perm _
  have one : ∀ x, One T x := fun x a ha => by
    obtain ⟨e,h1,rfl⟩ := List.mem_map.1 (pT.mem_iff.1 ha)
    dsimp only [stamps]
    rw [unitsT_eq (reg.mv e h1)]
    exact unit_one hm _ _ (fun _ _ h => h) x
  have dst : ∀ x, Dst T x := fun x => by
    refine pT.symm.pairwise ?_ fun h u v => (h v u).symm
    rw [List.pairwise_map]
    exact reg.srt.imp fun h _ _ => ne_of_lt h
  have eT : chron T = T := List.mergeSort_of_sorted ((chron_le _).imp fun h => by simpa using h)
  have ws := wordAt_site one dst (fun x => by rw [eT]; exact ⟨_, (run_iff _ _ _).1 reg.run x⟩) t x
  rw [eT,← TV_filter T (fun r => decide (r ≤ t)) x] at ws
  have eq := chain_net _ _ _ ws.symm
  rw [net,((pT.filter (fun a => decide (a.t ≤ t))).map _).sum_eq,List.filter_map,List.map_map] at eq
  convert eq using 1
  rw [List.sum_map_ite]
  simp [Function.comp_def,stamps]

theorem closed_change (reg : RegT m (0,0) h) (x : Site) :
    (h.2.map fun e => change (stamps m e) x).sum = 0 := by
  have pT : (h.timed m).Perm (h.2.map (stamps m)) := chron_perm _
  have q := chain_net _ _ _ ((run_iff _ _ _).1 reg.run x)
  rw [net,(pT.map _).sum_eq,List.map_map,sub_self] at q
  exact q

theorem sub_sum {I : Type} {A : Type} [AddCommGroup A] (l : List I) (f g : I → A) :
    (l.map (fun e => f e - g e)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons,List.sum_cons,ih]; abel

theorem step_change (hm : 2 ≤ m) (reg : RegT m (0,0) h) (a : t ∈ Set.Ico 0 (dt m L))
    (ht : Clear m L t h) (x : Site) (k : ZMod L) :
    (h.2.map fun e => if slot m L t e.1 = k then change (stamps m e) x else 0).sum =
      (h.word m (time m L t (k+1).val) x).n - (h.word m (time m L t k.val) x).n := by
  rw [List.map_congr_left (fun e he =>
    slot_change a k (reg.rng e he).1 (reg.rng e he).2 (ht e he) (change (stamps m e) x)),
    List.sum_map_add,sub_sum,word_change hm reg,word_change hm reg]
  by_cases hk : k.val+1 = L
  · simp only [if_pos hk,closed_change reg]
    ring
  · simp [hk]
end Net
end FH.DT
#print axioms FH.DT.Net.step_change

