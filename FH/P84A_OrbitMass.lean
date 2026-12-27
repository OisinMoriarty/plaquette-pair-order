/-
Opening at a real face preserves the total occupation and permutes the sum over initial words.
-/
import FH.P84A_Rotation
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
variable {i i' j : PA.KT d}

def occupied (d J : ℕ) (T : List Timed) (i : PA.KT d) : ℝ :=
  ∫ t in (0:ℝ)..J, (count (sites d) (wordAt (perW i) (primary d T) t) : ℝ)

theorem Indexed.count (h : Indexed d J V T i j) (p : Place d J V) (g : Regular d J T)
    (ht : V.t0 ≤ t ∧ t ≤ V.t0 + J) :
    FH.count p.frame.sites (wordAt (perW j) (opening d J V T) t) =
      FH.count (sites d) (wordAt (perW i) (primary d T) (reduceTime J t)) := by
  let f := wordAt (perW i) (primary d T) (reduceTime J t)
  unfold FH.count
  exact (Finset.sum_congr rfl (fun _ hx => congrArg Letter.n (h.current p g hx ht))).trans
    (sum_red p.pos (corner V) (fun x => (f x).n))

theorem opening_integral (hJ : 0 < J) (a : ℝ) (f : ℝ → ℝ)
    (hf : ∀ s t, IntervalIntegrable f volume s t) :
    ∫ t in a..a+J, f (reduceTime J t) = ∫ t in (0:ℝ)..J, f t := by
  have b := reduceTime_rng hJ a
  have j : (0:ℝ) < J := by exact_mod_cast hJ
  have r := (open_circle b.1 b.2 hf).2
  have e := intervalIntegral.integral_comp_add_right
    (a:=reduceTime J a) (b:=reduceTime J a+J) (fun t => f (reduceTime J t)) (epoch J a)
  rw [show reduceTime J a + J + epoch J a = a + J by linarith [epoch_eq J a],
    ← epoch_eq] at e
  refine e.symm.trans (Eq.trans ?_ r)
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith)] at ht
  have low := ht.1
  have high := ht.2
  simp only [epoch,reduceTime_add hJ]
  apply congrArg f
  split
  · exact reduceTime_id ⟨b.1.trans low,by assumption⟩
  · have q : reduceTime J (t-J) = reduceTime J t := (reduceTime_iff hJ).mpr ⟨-1,by push_cast; ring⟩
    rw [← q]
    exact reduceTime_id ⟨by linarith,by linarith⟩

theorem Indexed.occ (h : Indexed d J V T i j) (p : Place d J V) (g : Regular d J T) :
    occupation p.frame (perW j) (opening d J V T) = occupied d J T i := by
  let f (t : ℝ) := (FH.count (sites d) (wordAt (perW i) (primary d T) t) : ℝ)
  refine Eq.trans ?_ (opening_integral p.hJ V.t0 f (cnt_ii _ _ _))
  refine intervalIntegral.integral_congr fun t ht => ?_
  change t ∈ Set.uIcc V.t0 (V.t0+J) at ht
  rw [Set.uIcc_of_le (by simp)] at ht
  exact congrArg Int.cast (h.count p g ht)

theorem index_sum {β : Type} [AddCommMonoid β] (d J : ℕ) (V : Box) (T : List Timed)
    (f : PA.KT d → β) :
    ∑ i, (if run (primary d T) (perW i) = some (perW i) then f i else 0) =
      ∑ j, ∑ i, if Indexed d J V T i j then f i else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : run (primary d T) (perW i) = some (perW i)
  · have w (j) : Indexed d J V T i j ↔ endIndex d J V T i = j :=
      ⟨fun h => h.index,fun p => ⟨e,p⟩⟩
    simp [w,e]
  have n (j) : ¬ Indexed d J V T i j := fun h => e h.closed
  simp [n,e]

theorem Indexed.sum {β : Type} [AddCommMonoid β] (f : PA.KT d → β)
    (h : Indexed d J V T i j) (g : Regular d J T) :
    (∑ z, if Indexed d J V T z j then f z else 0) = f i := by
  have w (z) : Indexed d J V T z j ↔ z = i :=
    ⟨fun k => k.unique g h,fun e => e.symm ▸ h⟩
  simp [w]

#print axioms Indexed.count
#print axioms opening_integral
#print axioms Indexed.occ
#print axioms index_sum
#print axioms Indexed.sum
end FH.P84A
