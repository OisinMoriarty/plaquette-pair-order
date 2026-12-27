/-
Local strict order survives normalization and opening at the cut face.
-/
import FH.P84A_Circle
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

theorem pw_eq {α : Type} {M : List α} {R : α → α → Prop} {x y : α} (p : M.Pairwise R)
    (hx : x ∈ M) (hy : y ∈ M) (xy : ¬R x y) (yx : ¬R y x) : x = y := by
  induction M with
  | nil => cases hx
  | cons a M ih =>
    obtain ⟨k,r⟩ := List.pairwise_cons.mp p
    rcases List.mem_cons.mp hx with h|h <;> rcases List.mem_cons.mp hy with l|l
    · exact h.trans l.symm
    · subst x; exact (xy (k y l)).elim
    · subst y; exact (yx (k x h)).elim
    exact ih r h l

theorem single {W : List Unit1} (s : W.Pairwise (fun u v => u.x ≠ v.x)) (x : Site) :
    (W.filter fun r => decide (r.x=x)).length ≤ 1 := by
  have e : (W.filter fun r => decide (r.x=x)).Pairwise (fun _ _ => False) := by
    refine (s.filter _).imp_of_mem (fun {r v} hr hv f => f ?_)
    exact (of_decide_eq_true (List.mem_filter.mp hr).2).trans
      (of_decide_eq_true (List.mem_filter.mp hv).2).symm
  generalize (W.filter fun r => decide (r.x=x)) = U at *
  match U,e with
  | [], _ => simp
  | [_], _ => simp
  | _::_::_, h => exact ((List.pairwise_cons.mp h).1 _ List.mem_cons_self).elim

variable {r z : Unit1}
namespace Regular
variable (g : Regular d J T)
include g

theorem action_eq (hp : p ∈ T) (hq : q ∈ T)
    (hr : r ∈ p.us) (hz : z ∈ q.us) (e : redT d r.x = redT d z.x) (t : p.t = q.t) : p = q :=
  pw_eq g.sep hp hq (fun h => h _ hr _ hz e t) (fun h => h _ hz _ hr e.symm t.symm)

theorem unit_eq (hp : p ∈ T) (hr : r ∈ p.us) (hz : z ∈ p.us)
    (e : redT d r.x = redT d z.x) : r = z :=
  pw_eq (g.unit _ hp) hr hz (fun ne => ne e) (fun ne => ne e.symm)

theorem change (f : Unit1 → Unit1) (time : ℝ → ℝ)
    (f0 : ∀ u v, (f u).x = (f v).x → redT d u.x = redT d v.x)
    (t0 : ∀ s t : ℝ, (0 ≤ s ∧ s < J) → (0 ≤ t ∧ t < J) → time s = time t → s = t) :
    Separate (T.map (fun p => ⟨time p.t,p.us.map f,p.pin⟩)) := by
  constructor
  · intro x a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    refine single (W:=p.us.map f) ?_ _
    exact List.pairwise_map.mpr ((g.unit p hp).imp fun ne e => ne (f0 _ _ e))
  · intro x
    refine List.pairwise_map.mpr (g.sep.imp_of_mem (fun {p q} hp hq ne h k e => ?_))
    rcases h with ⟨u,hu,hu'⟩
    rcases k with ⟨v,hv,hv'⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact ne r hr z hz (f0 r z (hu'.trans hv'.symm)) (t0 _ _ (g.time p hp) (g.time q hq) e)

theorem standard : Separate (T.map (normT d)) :=
  g.change (reduceUnit d) id (fun _ _ h => h) (fun _ _ _ _ h => h)

theorem opened (h : Place d J V) : Separate (T.map (alignTimed d J V)) :=
  g.change (alignUnit d V) (cycleTime J V.t0) (by
    intro u v e
    have k := congrArg (redT d) e
    simp only [alignUnit,red_lf h.pos] at k
    exact k) (fun _ _ => cycleTime_inj h.hJ V.t0)

theorem times {q : En} (h : q ∈ TV (primary d T) x) : 0 ≤ q.1 ∧ q.1 < J := by
  obtain ⟨a,ha,_,_,_,rfl⟩ := mem_TV.mp (mem_TV_chron.mp h)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  exact g.time p hp

end Regular

#print axioms pw_eq
#print axioms Regular.action_eq
#print axioms Regular.unit_eq
#print axioms Regular.change
#print axioms Regular.standard
#print axioms Regular.opened
#print axioms Regular.times
end FH.P84A
