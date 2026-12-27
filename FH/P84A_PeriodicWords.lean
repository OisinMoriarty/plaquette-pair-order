/-
All five time copies show the same periodic trajectory on the half-open cover, with wordAt evaluated after ties.
-/
import FH.P84A_CopyList
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {a b c t s u : ℝ}
  {k m : ℤ} {p q : Timed}

open FH.DT
variable {Z : List En} {init f : Letter} {v : En}
variable {i i' j : PA.KT d}

theorem floor_in_periods (hJ : 0 < J) (ht : -2*(J:ℝ) ≤ t ∧ t < 3*J) :
    ⌊t / J⌋ ∈ periods := by
  have j : (0:ℝ) < J := by exact_mod_cast hJ
  have l : -2 ≤ ⌊t/J⌋ := Int.le_floor.mpr ((le_div_iff₀ j).mpr (by push_cast; exact ht.1))
  have r : ⌊t/J⌋ < 3 := Int.floor_lt.mpr ((div_lt_iff₀ j).mpr (by push_cast; exact ht.2))
  exact periods_mem.mpr ⟨l,by omega⟩

theorem prefix_repeat {K : List ℤ} (s : K.Pairwise (· < ·))
    (r : ∀ q ∈ Z, 0 ≤ q.1 ∧ q.1 < J) (hJ : 0 < J) (k : ⌊t/J⌋ ∈ K)
    (l : chain Z init = some init) :
    chain (beforeEn t (K.flatMap fun k => Z.map (shE J k))) init =
      chain (beforeEn (reduceTime J t) Z) init := by
  obtain ⟨A,B,e⟩ := List.append_of_mem k
  subst K
  obtain ⟨_,d,h⟩ := List.pairwise_append.mp s
  let n := ⌊t/J⌋
  have f := reduceTime_rng hJ t
  have m : reduceTime J t + (n:ℝ)*J = t := (epoch_eq J t).symm
  have left : beforeEn t (A.flatMap fun k => Z.map (shE J k)) =
      A.flatMap fun k => Z.map (shE J k) := by
    refine List.filter_eq_self.mpr (fun q hq => ?_)
    obtain ⟨i,hi,z⟩ := List.mem_flatMap.mp hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp z
    have p := ordered_periods (h i hi n List.mem_cons_self) (r _ hv) f
    exact decide_eq_true (p.le.trans_eq m)
  have right : beforeEn t (B.flatMap fun k => Z.map (shE J k)) = [] := by
    refine List.filter_eq_nil_iff.mpr (fun q hq hk => ?_)
    obtain ⟨i,hi,z⟩ := List.mem_flatMap.mp hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp z
    have p := ordered_periods ((List.pairwise_cons.mp d).1 i hi) f (r _ hv)
    exact (m.symm.trans_lt p).not_ge (of_decide_eq_true hk)
  have mid : beforeEn t (Z.map (shE J n)) = (beforeEn (reduceTime J t) Z).map (shE J n) := by
    rw [beforeEn,List.filter_map]
    refine congrArg _ (List.filter_congr fun v _ => ?_)
    simp only [Function.comp_apply,shE]
    exact decide_eq_decide.mpr (by constructor <;> intro h <;> linarith)
  have app (L R : List En) : beforeEn t (L ++ R) = beforeEn t L ++ beforeEn t R :=
    List.filter_append _ _
  rw [List.flatMap_append,List.flatMap_cons,app,app,left,right,List.append_nil,mid,
    chain_append,chain_rep l,Option.bind_some,chain_sh]

namespace Regular
variable (g : Regular d J T) (hd : 0 < d) (hJ : 0 < J)
  (h : run (primary d T) (perW i) = some (perW i))
include g hd hJ h

theorem run_lift : run (chron (copies d J T)) (perW i) = some (perW i) := by
  refine (run_iff _ _ _).mpr (fun x => ?_)
  by_cases hx : winS d x
  · rw [g.lift_list hd hJ hx,← perW_red i x]
    exact chain_rep ((run_iff _ _ _).mp h _) _
  have n : TV (chron (copies d J T)) x = [] :=
    List.eq_nil_iff_forall_not_mem.mpr (fun q h => hx ((g.mem_lift hd x q).mp h).1)
  rw [n]
  rfl

theorem nice_cover : Nice (liftH d J (perW i) T) :=
  (g.copies_separate hd hJ).nice (g.run_lift hd hJ h)

theorem word_lift (hx : winS d x) (ht : -2*(J:ℝ) ≤ t ∧ t < 3*J) :
    wordAt (perW i) (liftH d J (perW i) T).acts t x =
      wordAt (perW i) (primary d T) (reduceTime J t) (redT d x) := by
  apply Option.some.inj
  rw [lift_acts,← before_word (chron_so _) (g.run_lift hd hJ h),
    ← before_word (T:=primary d T) (chron_so _) h,
    g.lift_list hd hJ hx,← perW_red i x]
  exact prefix_repeat period_order (fun _ u => g.times u) hJ (floor_in_periods hJ ht)
    ((run_iff _ _ _).mp h _)

end Regular

theorem Indexed.lifted (h : Indexed d J V T i j) (p : Place d J V) (g : Regular d J T)
    (hx : x ∈ V.sites) (ht : V.t0 ≤ t ∧ t ≤ V.t1) :
    wordAt (perW i) (liftH d J (perW i) T).acts t x =
      wordAt (perW j) (opening d J V T) t x := by
  have r : -2*(J:ℝ) ≤ t ∧ t < 3*J := by constructor <;> linarith [p.lo,p.hi]
  rw [g.word_lift p.pos p.hJ h.closed (p.win hx) r]
  exact (h.current p g (p.sub.1 hx) ⟨ht.1,ht.2.trans p.sub.2.2⟩).symm

#print axioms floor_in_periods
#print axioms prefix_repeat
#print axioms Regular.run_lift
#print axioms Regular.nice_cover
#print axioms Regular.word_lift
#print axioms Indexed.lifted
end FH.P84A
