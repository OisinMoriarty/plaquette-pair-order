/-
An exact sitewise formula for every copy in the five-period cover.
-/
import FH.P84A_Copies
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

def periods : List ℤ := [-2,-1,0,1,2]

theorem periods_mem : k ∈ periods ↔ -2 ≤ k ∧ k ≤ 2 := by
  simp [periods]
  omega

theorem period_order : periods.Pairwise (· < ·) := by decide

theorem lift_coord {B v x : ℤ} (hd : 0 < d) (hv : 0 ≤ v ∧ v ≤ d)
    (hx : -(B-1)*(d:ℤ) ≤ x ∧ x < B*d) (e : v % d = x % d) :
    ∃ r : ℤ, (-B ≤ r ∧ r ≤ B) ∧ v+r*d=x := by
  obtain ⟨r,t⟩ : (d:ℤ) ∣ x - v := Int.ModEq.dvd e
  have d0 : (0:ℤ) < d := by omega
  refine ⟨r,⟨?_,?_⟩,by linarith⟩
  · by_contra! q
    linarith [mul_lt_mul_of_pos_right q d0]
  · by_contra! q
    linarith [mul_lt_mul_of_pos_right q d0]

theorem lift_unit {B : ℤ} (hB : 0 ≤ B) (hd : 0 < d) {r : Unit1}
    (hr : (0 ≤ r.x.1 ∧ r.x.1 ≤ d) ∧ 0 ≤ r.x.2 ∧ r.x.2 ≤ d)
    (hx : -(B-1)*(d:ℤ) ≤ x.1 ∧ x.1 < B*d ∧ -(B-1)*(d:ℤ) ≤ x.2 ∧ x.2 < B*d)
    (e : redT d r.x = redT d x) (hk : -B ≤ k ∧ k ≤ B) :
    ∃ o ∈ cps B, o.2.2 = k ∧ (shU d o r).x = x := by
  obtain ⟨i,hi,ei⟩ := lift_coord hd hr.1 ⟨hx.1,hx.2.1⟩ (congrArg Prod.fst e)
  obtain ⟨j,hj,ej⟩ := lift_coord hd hr.2 hx.2.2 (congrArg Prod.snd e)
  exact ⟨(i,j,k),(mem_cps hB).mpr ⟨hi,hj,hk⟩,rfl,Prod.ext ei ej⟩

theorem Regular.mem_lift (g : Regular d J T) (hd : 0 < d) (x : Site) (v : En) :
    v ∈ TV (chron (copies d J T)) x ↔
      winS d x ∧ ∃ k ∈ periods, ∃ q ∈ TV (primary d T) (redT d x), shE J k q = v := by
  rw [mem_TV_chron,mem_TV]
  constructor
  · rintro ⟨a,ha,u,hu,hx,rfl⟩
    obtain ⟨o,_,k,p,hp,rfl⟩ := mem_copies.mp ha
    obtain ⟨l,m⟩ := List.mem_filter.mp hu
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp l
    refine ⟨hx ▸ (of_decide_eq_true m),o.2.2,periods_mem.mpr k,(p.t,r.a,r.a',p.pin),?_,rfl⟩
    exact mem_primary.mpr ⟨p,hp,r,hr,(shU_red _ _ _).symm.trans (congrArg (redT d) hx),rfl⟩
  · rintro ⟨hx,k,hk,q,hq,rfl⟩
    obtain ⟨p,hp,r,hr,e,rfl⟩ := mem_primary.mp hq
    have b := periods_mem.mp hk
    obtain ⟨o,ho,s,l⟩ := lift_unit (B:=3) (by norm_num) hd (g.range _ hp _ hr)
      (by norm_num; exact hx) e (k:=k) (by omega)
    refine ⟨_,mem_copies.mpr ⟨o,ho,by omega,p,hp,rfl⟩,shU d o r,
      List.mem_filter.mpr ⟨List.mem_map_of_mem hr,?_⟩,l,?_⟩
    · rw [l]; exact decide_eq_true hx
    · simp only [shE,copied,shU,s]

theorem ordered_periods (e : k < m) (r : 0 ≤ t ∧ t < J) (s : 0 ≤ u ∧ u < J) :
    t + k*J < u + m*J := by
  have l : (k:ℝ)+1 ≤ m := by exact_mod_cast e
  linarith [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg J : (0:ℝ) ≤ J)]

theorem srt_repeat {K : List ℤ} (g : K.Pairwise (· < ·))
    (r : ∀ q ∈ Z, 0 ≤ q.1 ∧ q.1 < J) (s : R4.Srt Z) :
    R4.Srt (K.flatMap fun k => Z.map (shE J k)) := by
  refine List.pairwise_flatMap.mpr ⟨fun k _ => List.pairwise_map.mpr
    (s.imp (fun e => by simpa [shE] using e)),?_⟩
  refine g.imp (fun {k m} e p hp q hq => ?_)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  exact ordered_periods e (r _ hu) (r _ hv)

theorem Regular.lift_list (g : Regular d J T) (hd : 0 < d) (hJ : 0 < J)
    (hx : winS d x) :
    TV (chron (copies d J T)) x = periods.flatMap fun k =>
      (TV (primary d T) (redT d x)).map (shE J k) := by
  refine ((g.copies_separate hd hJ).srt x).eq
    (srt_repeat period_order (fun _ h => g.times h) (g.standard.srt _)) (fun q => ?_)
  rw [g.mem_lift hd,and_iff_right hx]
  simp only [List.mem_flatMap,List.mem_map]

#print axioms lift_coord
#print axioms lift_unit
#print axioms Regular.mem_lift
#print axioms ordered_periods
#print axioms srt_repeat
#print axioms Regular.lift_list
end FH.P84A
