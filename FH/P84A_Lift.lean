/-
The central period of the actual five-period lift, at arbitrary spatial side and temporal height.
-/
import FH.P84A_Path
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

open FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {x : Site}

def prior (u : ℕ) (T : List En) :=
  ([-2,-1] : List ℤ).flatMap fun j => T.map (shE u j)

theorem prior_strict {T : List En} (h : R4.Srt T)
    (p : ∀ q ∈ T, 0 < q.1 ∧ q.1 < u) : R4.Srt (prior u T) := by
  unfold prior R4.Srt
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => ?_,?_⟩
  · rw [List.pairwise_map]
    exact h.imp (fun h => by simpa [shE] using h)
  · refine List.pairwise_cons.2 ⟨fun j hj q hq r hr => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.1 hj] at hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.1 hr
    simp only [shE]
    push_cast
    linarith [(p y hy).2,(p z hz).1]

theorem prior_time {T : List En} (p : ∀ q ∈ T, 0 < q.1 ∧ q.1 < u)
    {q : En} (h : q ∈ prior u T) : q.1 < 0 := by
  obtain ⟨j,hj,v⟩ := List.mem_flatMap.1 h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.1 v
  have e := p r hr
  simp only [shE]
  simp at hj
  rcases hj with rfl|rfl <;> push_cast <;> linarith

section
variable (hd : 2 ≤ d) (D : Dt d u w ts ev) (hx : winS d x)
include hd D hx

theorem lifted_entries (q : En) :
    q ∈ TV (liftH d u w (b0 ts ev)).acts x ↔
      ∃ j : ℤ, -2 ≤ j ∧ j ≤ 2 ∧ ∃ p ∈ TV (bT d ts ev) (redT d x), shE u j p = q := by
  rw [liftH_eq]
  change q ∈ TV (chron _) x ↔ _
  rw [mem_TV_chron,mem_TVraw (by omega) D.ok,and_iff_right hx]
  constructor
  · rintro ⟨j,⟨j0,j1⟩,i,m,t,f⟩
    exact ⟨j,j0,j1,(ts i,q.2),(mem_TVb x _).2 ⟨i,m,rfl,f⟩,Prod.ext t.symm rfl⟩
  · rintro ⟨j,j0,j1,p,hp,rfl⟩
    obtain ⟨i,m,t,f⟩ := (mem_TVb x p).1 hp
    exact ⟨j,⟨j0,j1⟩,i,m,by simp only [shE,t],f⟩

theorem through_period {t : ℝ} (ht : t < u) (q : En) :
    q ∈ TV (liftH d u w (b0 ts ev)).acts x → q.1 ≤ t →
      q ∈ prior u (TV (bT d ts ev) (redT d x)) ∨ q ∈ TV (bT d ts ev) (redT d x) := by
  rw [lifted_entries hd D hx]
  rintro ⟨j,hj,_,p,hp,rfl⟩ hq
  obtain ⟨i,_,e,_⟩ := (mem_TVb x p).mp hp
  have h0 : j ≤ 0 := by
    by_contra! h
    have h' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    simp only [shE,e] at hq
    nlinarith [(D.rng i).1]
  rcases lt_or_eq_of_le h0 with h|rfl
  · exact Or.inl (List.mem_flatMap.2 ⟨j,by simp; omega,List.mem_map_of_mem hp⟩)
  · right
    simpa [shE] using hp

omit hd hx in
theorem entry_time (x : Site) :
    ∀ q ∈ TV (bT d ts ev) (redT d x), 0 < q.1 ∧ q.1 < u := by
  intro q hq
  obtain ⟨i,_,e,_⟩ := (mem_TVb x q).mp hq
  rw [e]
  exact D.rng i

theorem central_entries {q : En} (h0 : 0 ≤ q.1) (h1 : q.1 < u) :
    q ∈ TV (liftH d u w (b0 ts ev)).acts x ↔ q ∈ TV (bT d ts ev) (redT d x) := by
  refine ⟨fun g => (through_period hd D hx h1 _ g le_rfl).resolve_left (fun h =>
    h0.not_gt (prior_time (entry_time D x) h)),fun h => ?_⟩
  exact (lifted_entries hd D hx _).2 ⟨0,by norm_num,by norm_num,q,h,by simp [shE]⟩

theorem central_prefix {t : ℝ} (h0 : 0 ≤ t) (h1 : t < u) :
    (TV (liftH d u w (b0 ts ev)).acts x).filter (fun q => decide (q.1 ≤ t)) =
      prior u (TV (bT d ts ev) (redT d x)) ++
      (TV (bT d ts ev) (redT d x)).filter (fun q => decide (q.1 ≤ t)) := by
  have s := srt_bT hd D.mono (ev:=ev) (redT d x)
  have p := entry_time D x
  refine R4.Srt.eq (((nice_lift hd D).srt x).filter _) ?_ (fun q => ?_)
  · exact List.pairwise_append.2 ⟨prior_strict s p,s.filter _,fun q hq r hr =>
      (prior_time p hq).trans (p r (List.mem_filter.1 hr).1).1⟩
  · rw [List.mem_append,List.mem_filter,List.mem_filter]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨g,k⟩
      exact (through_period hd D hx h1 q g k).imp_right (fun r => ⟨r,k⟩)
    · rintro (g|⟨g,k⟩)
      · refine ⟨?_,(prior_time p g).le.trans h0⟩
        obtain ⟨j,hj,r⟩ := List.mem_flatMap.1 g
        obtain ⟨v,hv,e⟩ := List.mem_map.1 r
        simp at hj
        exact (lifted_entries hd D hx _).2 ⟨j,by omega,by omega,v,hv,e⟩
      · exact ⟨(central_entries hd D hx (p _ g).1.le (p _ g).2).2 g,k⟩

end

#print axioms lifted_entries
#print axioms central_entries
#print axioms central_prefix
end FH.P84A
