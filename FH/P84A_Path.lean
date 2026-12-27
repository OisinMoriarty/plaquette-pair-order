/-
Path splitting and uniqueness of the intermediate word on the spatial torus.
-/
import FH.P84A_CutPrice
import FH.P84A_Transpose
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

theorem in_region (hd : 0 < d) (L : List Ev) : InRegion (sites d) (acts d L) := by
  intro q hq
  obtain ⟨e,_,rfl⟩ := List.mem_map.1 hq
  exact PA.tun_dom hd e.2

theorem recover (hd : 0 < d) (r : run (acts d L) (canonicalWord i) = some w) :
    canonicalWord (PA.res d w) = w := by
  have h := canonical (in_region hd L) (i:=rsw (sites d) (perW i)) r
  have eq : rsw (sites d) (perW (PA.res d w)) = rsw (sites d) w := by
    funext x
    exact PA.res_eq.mp (PA.res_perW _) x x.2
  rw [canonicalWord,eq,h]

theorem away_split (h : Srt L) (t : ℝ) (ht : ∀ q ∈ L, q.1 ≠ t) :
    L = early t L ++ late t L := by
  have s : L.filter (fun q => decide (q.1 ≤ t)) = early t L := by
    refine List.filter_congr fun q hq => ?_
    exact decide_eq_decide.2 ⟨fun l => lt_of_le_of_ne l (ht q hq),fun l => l.le⟩
  exact (FH.HX.Cu.split_at Prod.fst (h.imp fun h => h.le) t).trans
    (congrArg (· ++ late t L) s)

theorem split_actions (d : ℕ) (h : Srt L) (t : ℝ) (ht : ∀ q ∈ L, q.1 ≠ t) :
    acts d L = acts d (early t L) ++ acts d (late t L) := by
  exact (congrArg (acts d) (away_split h t ht)).trans (List.map_append ..)

theorem seam_path (h : Srt L)
    (left : run (acts d (early b L)) w = some y)
    (right : run (acts d (late b L)) y = some z) :
    Temporal.Path (b:ℝ) (acts d (early b L)) (acts d (late b L)) w y z := by
  refine ⟨(acts_strict d (L:=early b L) (List.Pairwise.filter _ h)).imp (fun h => h.le),
    (acts_strict d (L:=late b L) (List.Pairwise.filter _ h)).imp (fun h => h.le),
    ?_,?_,left,right⟩
  · intro q hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.1 hq
    exact of_decide_eq_true (List.mem_filter.1 he).2
  · intro q hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.1 hq
    exact of_decide_eq_true (List.mem_filter.1 he).2

def mid (d : ℕ) (b : ℤ) (i : PA.KT d) (L : List Ev) : PA.KT d :=
  PA.res d ((run (acts d (early b L)) (canonicalWord i)).getD (canonicalWord i))

def joins (d : ℕ) (b : ℤ) (i m k : PA.KT d) (L : List Ev) : Prop :=
  legal d L ∧ Temporal.Path (b:ℝ) (acts d (early b L)) (acts d (late b L))
    (canonicalWord i) (canonicalWord m) (canonicalWord k)

def pair (P : Params) (Φ : MPot) (d : ℕ) (a b c : ℤ) (i m k : PA.KT d)
    (L : List Ev) : ℝ≥0∞ :=
  density P Φ d a b i m (early b L) * density P Φ d b c m k (late b L)

theorem join_of_one (hd : 0 < d) (h : Srt L) (ht : ∀ q ∈ L, q.1 ≠ b)
    (g : density P Φ d a c i k L ≠ 0) :
    joins d b i (mid d b i L) k L := by
  have u : legal d L ∧ run (acts d L) (canonicalWord i) = some (canonicalWord k) := by
    by_contra n
    exact g (if_neg n)
  obtain ⟨ok,r⟩ := u
  rw [split_actions d h b ht,FH.Fin.run_append] at r
  obtain ⟨v,e,f⟩ := Option.bind_eq_some_iff.mp r
  unfold mid
  rw [e,Option.getD_some]
  unfold joins
  rw [recover hd e]
  exact ⟨ok,seam_path h e f⟩

theorem join_of_two (h : Srt L) (ht : ∀ q ∈ L, q.1 ≠ b)
    (g : pair P Φ d a b c i m k L ≠ 0) : joins d b i m k L := by
  have first : legal d (early b L) ∧
      run (acts d (early b L)) (canonicalWord i) = some (canonicalWord m) := by
    by_contra n
    exact left_ne_zero_of_mul g (if_neg n)
  have last : legal d (late b L) ∧
      run (acts d (late b L)) (canonicalWord m) = some (canonicalWord k) := by
    by_contra n
    exact right_ne_zero_of_mul g (if_neg n)
  refine ⟨?_,seam_path h first.2 last.2⟩
  intro q hq
  rw [away_split h b ht] at hq
  exact (List.mem_append.1 hq).elim (first.1 q) (last.1 q)

theorem mid_unique (p : joins d b i m k L) : m = mid d b i L := by
  unfold mid
  rw [p.2.first_run,Option.getD_some,res_canonical]

theorem pair_unique (h : Srt L) (ht : ∀ q ∈ L, q.1 ≠ b) :
    (∑ m, pair P Φ d a b c i m k L) = pair P Φ d a b c i (mid d b i L) k L := by
  refine Finset.sum_eq_single _ (fun m _ ne => ?_) (fun n => False.elim (n (Finset.mem_univ _)))
  by_contra f
  exact ne (mid_unique (join_of_two h ht f))

#print axioms recover
#print axioms away_split
#print axioms join_of_one
#print axioms join_of_two
#print axioms pair_unique
end FH.P84A
