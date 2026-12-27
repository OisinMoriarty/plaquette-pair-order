/- Valid subpaths on (t,u], with time ties assigned to their actual side. -/
import FH.I17_Speed
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
open FH.Fin

def window (l : List Timed) (t u : ℝ) :=
  (l.filter fun e => decide (¬ e.t ≤ t)).filter fun e => decide (e.t ≤ u)

theorem window_sub (l : List Timed) (t u : ℝ) : (window l t u).Sublist l :=
  List.filter_sublist.trans List.filter_sublist

theorem mem_window : e ∈ window l t u ↔ e ∈ l ∧ t < e.t ∧ e.t ≤ u := by
  simp [window,and_comm]

theorem run_window (h : l.Pairwise fun a b => a.t ≤ b.t)
    (v : run l w₀ = some w₁) (t u : ℝ) :
    ∃ w₂, run (window l t u) (wordAt w₀ l t) = some w₂ := by
  have fl := h.filter (fun a => decide (a.t ≤ t))
  have fix : chron (l.filter (fun a => decide (a.t ≤ t))) = l.filter (fun a => decide (a.t ≤ t)) :=
    List.mergeSort_of_sorted (fl.imp fun h => by simpa using h)
  rw [sorted_split t l h,run_append,Option.bind_eq_some_iff] at v
  obtain ⟨z,r,v⟩ := v
  rw [wordAt,fix,r,Option.getD_some]
  rw [sorted_split u _ (h.filter (fun a => decide (¬ a.t ≤ t))),
    run_append,Option.bind_eq_some_iff] at v
  exact ⟨v.choose,v.choose_spec.1⟩

theorem counted (p : Timed → Bool) (l : List Timed) :
    (l.filter p).length = (l.map fun e => if p e then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h,ih,Nat.add_comm]

def freeAt (fl : FreeList) (i : Fin fl.1) : Timed :=
  ⟨fl.2.1 i,(fl.2.2 i).units,(fl.2.2 i).isPin⟩

def path (l : List Timed) (fl : FreeList) := allActs l fl.2.1 fl.2.2

theorem path_mem {fl : FreeList} :
    e ∈ path l fl ↔ e ∈ l ∨ ∃ i, freeAt fl i = e := by
  rw [path,allActs,(FH.Fin.chron_perm _).mem_iff,List.mem_append,List.mem_ofFn']
  rfl

theorem window_count {fl : FreeList} {f : ℝ → ℤ}
    (p : l'.Sublist (window (path l fl) t u))
    (q : ∀ a ∈ l', f a.t = j)
    (z : ∀ a ∈ l, t < a.t → a.t ≤ u → ¬ touches x d a) :
    nearCount x d l' ≤ (Finset.univ.filter fun i =>
      let a := freeAt fl i
      t < a.t ∧ a.t ≤ u ∧ f a.t = j ∧ touches x d a).card := by
  let g (a : Timed) := decide (t < a.t ∧ a.t ≤ u ∧ f a.t = j ∧ touches x d a)
  have c : l'.filter (fun a => decide (touches x d a)) = l'.filter g := by
    refine List.filter_congr fun a ha => ?_
    obtain ⟨-,b,c⟩ := mem_window.mp (p.subset ha)
    simp [g,b,c,q a ha]
  have h := (p.trans (window_sub _ _ _)).filter g
  rw [nearCount,c]
  refine h.length_le.trans_eq ?_
  have k : l.filter g = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro a ha o
    obtain ⟨b,c,-,d⟩ := of_decide_eq_true o
    exact z a ha b c d
  change ((chron (l ++ List.ofFn (freeAt fl))).filter g).length = _
  rw [((FH.Fin.chron_perm _).filter g).length_eq,List.filter_append,k,List.nil_append,counted,
    List.map_ofFn,List.sum_ofFn,Finset.card_filter]
  simp [g]

#print axioms window_count
end FH.I17
