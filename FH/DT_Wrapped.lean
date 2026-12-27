/-
Separate the list of crossing events into wrapped moves and internal cuts. Trace the word through the opening of the torus. This combines the sitewise argument from HX_WZP with DT_Box.word_wp.
-/
import FH.DT_Reweight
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

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

theorem avoid_wrap (D : Dv I B (FHG.tbox m m) S) {i : ι} (hi : i ∈ I)
    {y : Ev} (a : inP (B i) y.1 y.2) : ¬ Wr m y.2 := by
  rintro ⟨u,hu,hx⟩
  exact hx ((D.sub i hi).1 (a.1 u hu))

theorem inner_cuts (D : Dv I B (FHG.tbox m m) S) {i : ι} (hi : i ∈ I) (ℓ : List Ev) :
    innerList (B i) (cuts m ℓ) = innerList (B i) ℓ := by
  unfold innerList cuts
  rw [List.filter_filter]
  refine List.filter_congr fun y _ => ?_
  simp
  exact avoid_wrap D hi (y:=y)

theorem cuts_perm (hp : L.Perm (ℓ.filter fun y => Cr I B y.1 y.2)) (m : ℕ) :
    (cuts m L).Perm ((cuts m ℓ).filter fun y => Cr I B y.1 y.2) := by
  refine (hp.filter _).trans ?_
  unfold cuts
  rw [List.filter_filter,List.filter_filter]
  exact List.Perm.of_eq (List.filter_congr fun _ _ => by simp [Bool.and_comm])

theorem wraps_eq (valid : ∀ y ∈ L, FHG.okT m y.2 ∧ 0 < y.1 ∧ y.1 < m) :
    wraps m L = L.filter fun y => Wr m y.2 := by
  refine List.filter_congr fun y hy => ?_
  simp [valid y hy]

theorem wrapped (y : Ev) (hy : y ∈ wraps m L) : Wr m y.2 :=
  (of_decide_eq_true (List.mem_filter.1 hy).2).1

theorem unwrapped (y : Ev) (hy : y ∈ cuts m L) : ¬Wr m y.2 :=
  of_decide_eq_true (List.mem_filter.1 hy).2

theorem combine (valid : ∀ y ∈ L, FHG.okT m y.2 ∧ 0 < y.1 ∧ y.1 < m) :
    (wraps m L ++ cuts m L).Perm L := by
  rw [wraps_eq valid]
  unfold cuts
  simpa only [decide_not] using List.filter_append_perm (fun y : Ev => decide (Wr m y.2)) L

theorem split_wrap (D : Dv I B (FHG.tbox m m) S)
    (valid : ∀ y ∈ ℓ, FHG.okT m y.2 ∧ 0 < y.1 ∧ y.1 < m)
    (hp : L.Perm (ℓ.filter fun y => Cr I B y.1 y.2)) :
    (wraps m L ++ cuts m ℓ).Perm ℓ := by
  have eq : wraps m L = L.filter fun y => Wr m y.2 :=
    wraps_eq (fun y hy => valid y (List.mem_filter.1 (hp.mem_iff.1 hy)).1)
  refine List.Perm.trans (l₂ := wraps m ℓ ++ cuts m ℓ) (List.Perm.append_right _ ?_) (combine valid)
  rw [eq,wraps_eq valid]
  refine (hp.filter _).trans ?_
  rw [List.filter_filter]
  refine List.Perm.of_eq (List.filter_congr fun y _ => ?_)
  have c : Wr m y.2 → Cr I B y.1 y.2 := fun h i hi a => avoid_wrap D hi (y:=y) a h
  simp
  exact c

theorem word_opened (hm : 2 ≤ m) (D : Dt m m (wp m w) ts ev)
    (mv : ∀ i, Mv m (ev i)) (cl : run (bT m ts ev) w = some w)
    (hp : (wraps m L ++ cuts m (lst ts ev)).Perm (lst ts ev))
    (t : ℝ) {x : Site} (hx : x ∈ (FHG.tbox m m).sites) :
    wordAt (wp m w) (chron ((seam m (wp m w) L).timed ++
      (cuts m (lst ts ev)).map FH.HX.Cu.tmE)) t x = (tH w ts ev).word m t x := by
  have a := word_bx hm D hp wrapped unwrapped t x
  have o : ∀ x, FH.R4.One (bT m ts ev) x := fun x a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact unit_one hm _ _ (fun u v h => h) x
  have s : ∀ x, FH.R4.Dst (bT m ts ev) x := fun _ =>
    List.pairwise_ofFn.2 fun i j h _ _ => (D.mono h).ne
  have b := FH.R4.wordAt_site o s (fun x => by rw [chron_bT D.mono]; exact ⟨_, D.run x⟩) t x
  rw [chron_bT D.mono] at b
  rw [THist.word,timed_bT D.mono mv,show (tH w ts ev).1 = w by rfl,word_wp hm D.mono cl t (bx_red hx)]
  exact Option.some.inj (a.trans b.symm)

end Partition
end FH.DT
#print axioms FH.DT.Partition.word_opened
#print axioms FH.DT.Partition.split_wrap

