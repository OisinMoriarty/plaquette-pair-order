/-
The cells affected by a change of move times by at most one unit. Every affected move costs a fixed number of cell charges, uniformly including the seam.
-/
import FH.DT_Retime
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

open Classical FHG
variable {m n : ℕ} {w : Word} {ts us : Fin n → ℝ} {ev : Fin n → FreeEvent} {T : Finset (Fin n)}

def pcost : ℕ := (cps 3).toFinset.card * 6
def hitA (a : Timed) : Finset Cell :=
  (a.us.map Unit1.x).toFinset ×ˢ Finset.Icc (⌊a.t⌋ - 1) (⌊a.t⌋ + 1)
def hitT (m : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (T : Finset (Fin n)) : Finset Cell :=
  T.biUnion fun i => (cps 3).toFinset.biUnion fun c => hitA (rawE m m ts ev c i)

theorem hitA_card {a : Timed} (h : a.us.length ≤ 2) : (hitA a).card ≤ 6 := by
  rw [hitA,Finset.card_product,Int.card_Icc,
    show (⌊a.t⌋ + 1 + 1 - (⌊a.t⌋ - 1)).toNat = 3 by omega]
  have e := List.toFinset_card_le (a.us.map Unit1.x)
  rw [List.length_map] at e
  omega

theorem hitT_card : (hitT m ts ev T).card ≤ T.card * pcost := by
  refine Finset.card_biUnion_le.trans (le_trans (b := ∑ _i ∈ T, pcost) (Finset.sum_le_sum fun i _ => ?_) (by simp))
  refine Finset.card_biUnion_le.trans (le_trans (b := ∑ _c ∈ (cps 3).toFinset, 6) (Finset.sum_le_sum fun c _ => ?_) (by simp [pcost]))
  refine hitA_card ((List.length_filter_le _ _).trans ?_)
  rw [List.length_map]
  cases ev i <;> simp [FreeEvent.units]

theorem hitA_miss {t t' : ℝ} (h : |t' - t| ≤ 1) {j : ℤ}
    (a : j ∉ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1)) :
    (t < (j:ℝ) ∧ t' < (j:ℝ)) ∨ ((j:ℝ)+1 ≤ t ∧ (j:ℝ)+1 ≤ t') := by
  rw [Finset.mem_Icc] at a
  rw [abs_le] at h
  by_cases k : ⌊t⌋ + 1 < j
  · have u : (⌊t⌋:ℝ) + 2 ≤ j := by exact_mod_cast (by omega : ⌊t⌋ + 2 ≤ j)
    left; constructor <;> linarith [Int.lt_floor_add_one t]
  · have u : (j:ℝ) + 2 ≤ ⌊t⌋ := by exact_mod_cast (by omega : j + 2 ≤ ⌊t⌋)
    right; constructor <;> linarith [Int.floor_le t]

variable (r : Retime m ts us T) (D : Dt m m w ts ev)
include r D
theorem tv_miss {z : Cell} (hz : z ∉ hitT m ts ev T)
    (q : En) (hq : q ∈ TV (liftH m m w (b0 ts ev)).acts z.1) :
    let p := rtEn m ts us q
    p = q ∨ (q.1 < (z.2:ℝ) ∧ p.1 < (z.2:ℝ)) ∨ ((z.2:ℝ)+1 ≤ q.1 ∧ (z.2:ℝ)+1 ≤ p.1) := by
  change q ∈ TV (chron (raw m m ts ev)) z.1 at hq
  rw [mem_TV_chron,mem_TV] at hq
  obtain ⟨a,ha,u,hu,hx,rfl⟩ := hq
  obtain ⟨c,hc,-,i,rfl⟩ := (mem_raw ts ev a).1 ha
  by_cases hi : i ∈ T
  · right
    let a := rawE m m ts ev c i
    refine hitA_miss (t := a.t) ?_ ?_
    · change |rtTime m ts us (ts i + c.2.2*m) - (ts i + c.2.2*m)| ≤ 1
      rw [rt_eq D,add_sub_add_right_eq_sub]
      exact r.near i
    · intro h
      apply hz
      rw [hitT,Finset.mem_biUnion]
      refine ⟨i,hi,?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨c,by rw [List.mem_toFinset]; exact hc,?_⟩
      rw [hitA,Finset.mem_product,List.mem_toFinset,List.mem_map]
      exact ⟨⟨u,hu,hx⟩,h⟩
  · left
    exact Prod.ext ((rt_eq D us i c.2.2).trans (congrArg (· + (c.2.2:ℝ)*m) (r.same i hi))) rfl

theorem retime_agree (hm : 2 ≤ m) (D' : Dt m m w us ev)
    {X : Finset Cell} (hx : ∀ z ∈ X, z ∉ hitT m ts ev T) :
    AgreeOn X (liftH m m w (b0 ts ev)) (liftH m m w (b0 us ev)) := by
  intro z hz
  have n1 := nice_lift hm D
  have n2 := nice_lift hm D'
  let l := TV (liftH m m w (b0 ts ev)).acts z.1
  let f := rtEn m ts us
  have e := tv_miss r D (hx z hz)
  constructor
  · intro t ht
    have u := wordAt_site n1.one n1.dst (fun x => by rw [TV_chron (n1.one x) (n1.dst x) (n1.srt x)]; exact n1.rn x) t z.1
    have v := wordAt_site n2.one n2.dst (fun x => by rw [TV_chron (n2.one x) (n2.dst x) (n2.srt x)]; exact n2.rn x) t z.1
    rw [TV_chron (n1.one _) (n1.dst _) (n1.srt _)] at u
    rw [TV_chron (n2.one _) (n2.dst _) (n2.srt _),tv_time r D hm D',List.filter_map,
      chain_map (f := f) (fun _ => rfl)] at v
    refine Option.some.inj (u.trans (Eq.trans ?_ v.symm))
    refine congrArg (fun l => chain l (w z.1)) (List.filter_congr fun q hq => decide_eq_decide.2 ?_)
    change q.1 ≤ t ↔ (rtEn m ts us q).1 ≤ t
    rcases e q hq with a|a|a
    · rw [a]
    · exact iff_of_true (a.1.le.trans ht.1) (a.2.le.trans ht.1)
    · exact iff_of_false (not_le.2 (ht.2.trans_le a.1)) (not_le.2 (ht.2.trans_le a.2))
  · let p := fun q : En => decide (q.1 ∈ cellTime z.2)
    have eq : l.filter p = (l.map f).filter p := by
      rw [List.filter_map,show l.filter (p ∘ f) = l.filter p from List.filter_congr fun q hq => ?_]
      · exact (show l.filter p = (l.filter p).map id by simp).trans (List.map_congr_left fun q hq => by
          obtain ⟨h,h'⟩ := List.mem_filter.1 hq
          have t : q.1 ∈ cellTime z.2 := of_decide_eq_true h'
          rcases e q h with a|a|a
          · exact a.symm
          · exact absurd t.1 a.1.not_ge
          · exact absurd t.2 a.1.not_gt)
      · refine decide_eq_decide.2 ?_
        change (rtEn m ts us q).1 ∈ cellTime z.2 ↔ q.1 ∈ cellTime z.2
        rcases e q hq with a|a|a
        · rw [a]
        · exact iff_of_false (fun h => a.2.not_ge h.1) (fun h => a.1.not_ge h.1)
        · exact iff_of_false (fun h => a.2.not_gt h.2) (fun h => a.1.not_gt h.2)
    have u := list_TV (n1.one z.1) (cellTime z.2)
    have v := list_TV (n2.one z.1) (cellTime z.2)
    unfold l p f at eq
    rw [tv_time r D hm D',← eq] at v
    refine Eq.trans ?_ ((u.trans v.symm).trans ?_) <;> congr!

end FH.DT
#print axioms FH.DT.retime_agree
