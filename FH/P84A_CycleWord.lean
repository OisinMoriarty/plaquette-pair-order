/-
Exact prefix identities before and after the zero seam in a rotated period.
-/
import FH.P84A_Cycle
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

def prefixEn (J : ℕ) (a t : ℝ) (Z : List En) :=
  (afterEn (reduceTime J a) Z ++ beforeEn (reduceTime J a) Z).filter
    (fun q => decide (cycleTime J a q.1 ≤ t))

theorem pre_spin (J : ℕ) (a t : ℝ) (Z : List En) (f : Letter) :
    chain (beforeEn t (spin J a Z)) f = chain (prefixEn J a t Z) f := by
  rw [beforeEn,spin,List.filter_map,chain_map (f:=shiftEn J a) (fun _ => rfl)]
  rfl

theorem pre_left (r : ∀ q ∈ Z, 0 ≤ q.1 ∧ q.1 < J) (s : R4.Srt Z)
    (ht : a ≤ t) (lt : t < J + epoch J a) :
    beforeEn (reduceTime J a) Z ++ prefixEn J a t Z = beforeEn (t-epoch J a) Z := by
  have le : reduceTime J a ≤ t - epoch J a := by linarith [epoch_eq J a]
  have zr : (beforeEn (reduceTime J a) Z).filter (fun q => decide (cycleTime J a q.1 ≤ t)) = [] := by
    refine List.filter_eq_nil_iff.mpr (fun q h e => ?_)
    obtain ⟨m,k⟩ := List.mem_filter.mp h
    have g := of_decide_eq_true e
    rw [cycleTime,rr,if_neg (not_lt.mpr (of_decide_eq_true k))] at g
    linarith [(r q m).1]
  have l : beforeEn (t-epoch J a) (beforeEn (reduceTime J a) Z) = beforeEn (reduceTime J a) Z :=
    List.filter_eq_self.mpr (fun q h => decide_eq_true
      ((of_decide_eq_true (List.mem_filter.mp h).2).trans le))
  have e : (afterEn (reduceTime J a) Z).filter (fun q => decide (cycleTime J a q.1 ≤ t)) =
      beforeEn (t-epoch J a) (afterEn (reduceTime J a) Z) := by
    refine List.filter_congr (fun q h => ?_)
    rw [cycleTime,rr,if_pos (of_decide_eq_true (List.mem_filter.mp h).2)]
    exact decide_eq_decide.mpr le_sub_iff_add_le.symm
  rw [prefixEn,List.filter_append,zr,List.append_nil,e,← l]
  unfold beforeEn
  rw [← List.filter_append]
  exact congrArg (List.filter _) (cut_en s _).symm

theorem pre_right (r : ∀ q ∈ Z, 0 ≤ q.1 ∧ q.1 < J)
    (ht : t ≤ a + J) (le : J + epoch J a ≤ t) :
    prefixEn J a t Z = afterEn (reduceTime J a) Z ++ beforeEn (t-epoch J a-J) Z := by
  rw [prefixEn,List.filter_append]
  apply congrArg₂ List.append
  · refine List.filter_eq_self.mpr fun q h => ?_
    obtain ⟨m,k⟩ := List.mem_filter.mp h
    refine decide_eq_true ?_
    rw [cycleTime,rr,if_pos (of_decide_eq_true k)]
    linarith [(r q m).2]
  · rw [beforeEn,beforeEn,List.filter_filter]
    refine List.filter_congr (fun q _ => ?_)
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨q,p⟩
      rw [cycleTime,rr,if_neg (not_lt.mpr p)] at q
      linarith
    · intro h
      have p : q.1 ≤ reduceTime J a := by linarith [epoch_eq J a]
      refine ⟨?_,p⟩
      rw [cycleTime,rr,if_neg (not_lt.mpr p)]
      linarith

theorem Anchored.word (g : Anchored Z (reduceTime J a) init f)
    (r : ∀ q ∈ Z, 0 ≤ q.1 ∧ q.1 < J) (s : R4.Srt Z) (hJ : 0 < J)
    (ht : a ≤ t ∧ t ≤ a+J) :
    chain (beforeEn t (spin J a Z)) f =
      chain (beforeEn (reduceTime J t) Z) init := by
  rw [pre_spin]
  have b := reduceTime_rng hJ a
  have k : reduceTime J (t-epoch J a) = reduceTime J t :=
    (reduceTime_iff hJ).mpr ⟨-⌊a/J⌋,by unfold epoch; push_cast; ring⟩
  rcases lt_or_ge t (J + epoch J a) with l|l
  · have p : 0 ≤ t-epoch J a ∧ t-epoch J a < J := by
      constructor <;> linarith [epoch_eq J a]
    rw [← k,reduceTime_id p,← pre_left r s ht.1 l,chain_append,g.start,Option.bind_some]
  · have p : 0 ≤ t-epoch J a-J ∧ t-epoch J a-J < J := by
      constructor <;> linarith [epoch_eq J a]
    have q : reduceTime J (t-epoch J a-J) = reduceTime J (t-epoch J a) :=
      (reduceTime_iff hJ).mpr ⟨-1,by push_cast; ring⟩
    rw [← k,← q,reduceTime_id p,pre_right r ht.2 l,chain_append,g.stop s,Option.bind_some]

#print axioms pre_left
#print axioms pre_right
#print axioms Anchored.word
end FH.P84A
