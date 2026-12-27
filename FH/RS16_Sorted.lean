/-
All events of a completion have one strictly ordered labelling in the torus interval. Both coordinates of every move are in the fundamental square.
-/
import FH.RS16_Words
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

variable {i : ℕ} {bt : Fin i → ℝ} {be : Fin i → FreeEvent}

def ordered (M : Config) : Prop :=
  ∃ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), StrictMono ts ∧ ms ts ev = M

theorem ordered.from (h : StrictMono ts) (ev : Fin n → FreeEvent) :
    ordered (ms ts ev) := ⟨_,_,_,h,rfl⟩

theorem ordered.add {A B : Config} (a : ordered A) (b : ordered B)
    (off : ∀ x ∈ A, ∀ y ∈ B, x.1 ≠ y.1) : ordered (A+B) := by
  obtain ⟨i,s,f,o,rfl⟩ := a
  obtain ⟨j,t,g,p,rfl⟩ := b
  refine merge_ex s f t g ?_
  rw [Multiset.map_add]
  refine Multiset.nodup_add.mpr ⟨ms_nodup.mpr o.injective,ms_nodup.mpr p.injective,?_⟩
  refine Multiset.disjoint_left.mpr ?_
  intro q h h'
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨y,hy,m⟩ := Multiset.mem_map.mp h'
  exact off x hx y hy m.symm

theorem mem_time {z : ℝ × FreeEvent} (h : z ∈ ms ts ev) :
    ∃ i, (ts i,ev i) = z := by
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp h
  exact ⟨i,hi⟩

theorem Complete.sorted (c : Complete Q d ts ev ct ce ot oe st se w v) :
    ordered (ms ts ev + (ms ct ce + (ms ot oe + ms st se))) := by
  rw [←add_assoc,←add_assoc]
  have b := (ordered.from c.clock.1 ev).add (ordered.from c.time.1 ce) (by
    intro x hx y hy h
    obtain ⟨i,rfl⟩ := mem_time hx
    obtain ⟨j,rfl⟩ := mem_time hy
    exact c.fresh j ⟨i,h⟩)
  have a := b.add (ordered.from c.side.1 oe) (by
    intro x hx y hy h
    obtain ⟨j,rfl⟩ := mem_time hy
    refine c.sep j ?_
    rcases Multiset.mem_add.mp hx with u | u
    · obtain ⟨i,rfl⟩ := mem_time u;exact Or.inl ⟨i,h⟩
    obtain ⟨i,rfl⟩ := mem_time u;exact Or.inr ⟨i,h⟩)
  refine a.add (ordered.from c.seam.1 se) ?_
  intro x hx y hy
  obtain ⟨j,rfl⟩ := mem_time hy
  refine ne_of_lt (lt_trans ?_ (c.seam.2 j).1)
  rcases Multiset.mem_add.mp hx with hm | hm
  · rcases Multiset.mem_add.mp hm with h | h
    · obtain ⟨i,rfl⟩ := mem_time h;exact (c.clock.2 i).2
    obtain ⟨i,rfl⟩ := mem_time h;exact (c.time.2 i).2
  obtain ⟨i,rfl⟩ := mem_time hm;exact (c.side.2 i).2

def allEv (ts : Fin n → ℝ) (ev : Fin n → FreeEvent)
    (ct : Fin m → ℝ) (ce : Fin m → FreeEvent)
    (ot : Fin l → ℝ) (oe : Fin l → FreeEvent)
    (st : Fin k → ℝ) (se : Fin k → FreeEvent) :=
  ms ts ev + (ms ct ce + (ms ot oe + ms st se))

theorem Complete.in_grid (c : Complete Q d ts ev ct ce ot oe st se w v)
    (j : ms bt be = allEv ts ev ct ce ot oe st se) :
    (∀ i, (be i).ok (grid d)) ∧ ∀ i, 0 < bt i ∧ bt i < d := by
  have h0 : 0 < Q.t0 := by rw [c.t];norm_num
  have h1 : Q.t1 < d := by linarith [c.toFrame.hi]
  have h2 : 0 < Q.t1 := by rw [Box.t1];linarith [Q.hlen]
  have u : ∀ x ∈ ms bt be, x.2.ok (grid d) ∧ 0 < x.1 ∧ x.1 < d := by
    rw [j,allEv]
    intro z hz
    rcases Multiset.mem_add.mp hz with r|r
    · obtain ⟨j,rfl⟩ := mem_time r
      exact ⟨events_ok c.toFrame (c.legal j),h0.trans (c.clock.2 j).1,(c.clock.2 j).2.trans h1⟩
    rcases Multiset.mem_add.mp r with t|t
    · obtain ⟨j,rfl⟩ := mem_time t
      exact ⟨FreeEvent_ok_more c.toFrame.sub (c.inside j),h0.trans (c.time.2 j).1,(c.time.2 j).2.trans h1⟩
    rcases Multiset.mem_add.mp t with r'|r'
    · obtain ⟨j,rfl⟩ := mem_time r'
      exact ⟨FreeEvent_ok_more Finset.sdiff_subset (c.sideOk j),(c.side.2 j).1,(c.side.2 j).2.trans h1⟩
    obtain ⟨j,rfl⟩ := mem_time r'
    exact ⟨c.seamOk j,h2.trans (c.seam.2 j).1,(c.seam.2 j).2⟩
  have o := (ms_forall (ts:=bt) (ev:=be) (p:=fun t e => e.ok (grid d) ∧ 0 < t ∧ t < d)).mp u
  exact ⟨fun i => (o i).1,fun i => (o i).2⟩
#print axioms Complete.sorted
end FH.RS16
