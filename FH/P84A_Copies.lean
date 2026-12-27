/-
Site order in the actual finite cover of a marked history. Ties are compared only after a unit touches the same site.
-/
import FH.P84A_Marked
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

abbrev Offset := ℤ × ℤ × ℤ
variable {o o' : Offset} {r z : Unit1}

def copied (d J : ℕ) (o : Offset) (p : Timed) : Timed :=
  ⟨p.t + o.2.2*J,(p.us.map (shU d o)).filter (fun u => decide (winS d u.x)),p.pin⟩

def copies (d J : ℕ) (T : List Timed) :=
  (cps 3).flatMap fun o => if o.2.2 < -2 ∨ 2 < o.2.2 then [] else T.map (copied d J o)

theorem lift_acts (d J : ℕ) (w : Word) (T : List Timed) :
    (liftH d J w T).acts = chron (copies d J T) := rfl

theorem mem_copies :
    q ∈ copies d J T ↔ ∃ o ∈ cps 3, (-2 ≤ o.2.2 ∧ o.2.2 ≤ 2) ∧ ∃ p ∈ T, copied d J o p = q := by
  unfold copies
  rw [List.mem_flatMap]
  refine exists_congr (fun o => and_congr_right fun _ => ?_)
  split
  · simp; omega
  · rw [List.mem_map,and_iff_right (by omega)]

theorem shU_red (d : ℕ) (o : Offset) (r : Unit1) : redT d (shU d o r).x = redT d r.x := by
  simp [redT,shU]

theorem eq_shift (hJ : 0 < J) (h : 0 ≤ t ∧ t < J) (l : 0 ≤ u ∧ u < J)
    (e : t + k*J = u + m*J) : t = u ∧ k = m := by
  have b := congrArg (reduceTime J) e
  rw [reduceTime_add hJ,reduceTime_add hJ,reduceTime_id h,reduceTime_id l] at b
  subst u
  have j : (0:ℝ) < J := by exact_mod_cast hJ
  exact ⟨rfl,Int.cast_injective (mul_right_cancel₀ j.ne' (add_left_cancel e))⟩

namespace Regular
variable (g : Regular d J T)
include g

theorem same_offset (hd : 0 < d) (hJ : 0 < J) (hp : p ∈ T) (hq : q ∈ T)
    (hr : r ∈ p.us) (hz : z ∈ q.us) (e : (shU d o r).x = (shU d o' z).x)
    (eq : p.t + o.2.2 * J = q.t + o'.2.2 * J) : o = o' := by
  obtain ⟨t,b⟩ := eq_shift hJ (g.time p hp) (g.time q hq) eq
  have e' := congrArg (redT d) e
  rw [shU_red,shU_red] at e'
  obtain rfl := g.action_eq hp hq hr hz e' t
  obtain rfl := g.unit_eq hp hr hz e'
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  simp only [shU] at x y
  have d0 : (d:ℤ) ≠ 0 := by omega
  exact Prod.ext (mul_right_cancel₀ d0 (add_left_cancel x))
    (Prod.ext (mul_right_cancel₀ d0 (add_left_cancel y)) b)

theorem copied_separate (o : Offset) : Separate (T.map (copied d J o)) := by
  have c := g.change (shU d o) (fun t => t + (o.2.2:ℝ)*J)
    (fun u v h => by simpa only [shU_red] using congrArg (redT d) h)
    (fun _ _ _ _ e => add_right_cancel e)
  constructor
  · intro x a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    have w := c.one x _ (List.mem_map_of_mem hp)
    change (((p.us.map (shU d o)).filter _).filter _).length ≤ 1
    rw [List.filter_filter]
    refine le_trans (List.Sublist.length_le ?_) w
    exact List.monotone_filter_right _ (fun _ h => by simp only [Bool.and_eq_true] at h; exact h.1)
  · intro x
    have k := List.pairwise_map.mp (c.dst x)
    refine List.pairwise_map.mpr (k.imp fun {a b} ne hr hz => ?_)
    obtain ⟨u,hu,hx⟩ := hr
    obtain ⟨v,hv,hy⟩ := hz
    exact ne ⟨u,List.mem_of_mem_filter hu,hx⟩ ⟨v,List.mem_of_mem_filter hv,hy⟩

theorem copies_separate (hd : 0 < d) (hJ : 0 < J) : Separate (copies d J T) := by
  constructor
  · intro x a ha
    obtain ⟨o,_,_,p,hp,rfl⟩ := mem_copies.mp ha
    exact (g.copied_separate o).one x _ (List.mem_map_of_mem hp)
  · intro x
    refine List.pairwise_flatMap.mpr ⟨fun o _ => ?_,?_⟩
    · split
      · exact List.Pairwise.nil
      · exact (g.copied_separate o).dst x
    refine cps_nodup.imp (fun {o o'} ne a ha b hb hr hz e => ne ?_)
    split at ha
    · cases ha
    split at hb
    · cases hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨u,hu,hx⟩ := hr
    obtain ⟨v,hv,hy⟩ := hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hu)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hv)
    exact g.same_offset hd hJ hp hq hr hz (hx.trans hy.symm) e

end Regular

#print axioms mem_copies
#print axioms eq_shift
#print axioms Regular.same_offset
#print axioms Regular.copied_separate
#print axioms Regular.copies_separate
end FH.P84A
