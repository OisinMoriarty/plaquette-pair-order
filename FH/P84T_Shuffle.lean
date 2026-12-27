import FH.P84T_Period
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T.Wrap
open FH FH.P84A FH.HX.Cu FH.HX.Sh FH.QG.SH.MF Classical
open FH.RiskF (passes)
variable {d J n k : ℕ} {V : Box} {U : Multiset Ev → ℝ≥0∞}
    {s : Fin k → ℝ} {e : Fin k → FreeEvent} {t : Fin n → ℝ} {f : Fin n → FreeEvent}
    {S : Set ℝ} {I L ℓ : List Ev}

def copies (J : ℕ) (S : Set ℝ) : Set ℝ := ⋃ j : ℤ, (fun u : ℝ => u+j*J) '' S

theorem copies_countable (J : ℕ) (h : S.Countable) : (copies J S).Countable :=
  Set.countable_iUnion fun _ => h.image _

theorem avoid {u : ℝ} (h : u ∉ copies J S) : reduceTime J u ∉ S := by
  intro m
  exact h (Set.mem_iUnion.mpr ⟨⌊u/J⌋,_,m,sub_add_cancel _ _⟩)

structure Clean (J : ℕ) (S : Set ℝ) (ℓ : List Ev) : Prop where
  open_time : ∀ y ∈ ℓ, 0 < y.1 ∧ y.1 < J
  clear : passes S ℓ

structure Outer (d J : ℕ) (V : Box) (S : Set ℝ) (L : List Ev) : Prop extends Clean J S L where
  order : Srt L
  free : ∀ y ∈ L, ¬InCut d J V y.1 y.2

theorem outer_ok (p : Place d J V) (hs : s ∈ Sx 0 J k)
    (a : ∀ i, s i ∉ S) (r : ∀ i, out d J V (s i) (e i)) :
    Outer d J V S (lst s e) := by
  refine ⟨⟨lst_forall.mpr hs.2,lst_forall.mpr a⟩,srt_ofFn e hs.1,lst_forall.mpr ?_⟩
  exact fun i => mt (marked_iff p (hs.2 i)).mpr (r i)

def batch (s : Fin k → ℝ) (e : Fin k → FreeEvent) (X : Pay) :=
  fun M => FH.HX.Sh.up (assign X) (ms s e + M)

theorem batch_mm {X : Pay} (h : Borel X) (s : Fin k → ℝ) (e : Fin k → FreeEvent) :
    MM (batch s e X) := MM.addl (up_meas (assign X) h) s e

def barred (J : ℕ) (S : Set ℝ) (s : Fin k → ℝ) :=
  copies J (insert 0 (S ∪ Set.range s))

theorem barred_countable (J : ℕ) (h : S.Countable) (s : Fin k → ℝ) : (barred J S s).Countable :=
  copies_countable J ((h.union (Set.countable_range s)).insert _)

theorem nodup (p : Place d J V) (hs : StrictMono s) (ht : t ∈ Sx V.t0 V.t1 n)
    (a : ∀ i, t i ∉ barred J S s) (e : Fin k → FreeEvent) (f : Fin n → FreeEvent) :
    ((ms s e + (ms t f).map (reduceEv d J)).map Prod.fst).Nodup := by
  have z : (ms t f).map (reduceEv d J) = ms (reduceTime J ∘ t) (reduceFree d ∘ f) := by
    unfold ms; rw [Multiset.map_map];rfl
  rw [z,Multiset.map_add]
  have u (i) : V.t0 < t i ∧ t i ≤ V.t0 + J :=
    ⟨(ht.2 i).1,(ht.2 i).2.le.trans p.sub.2.2⟩
  have j : Function.Injective (reduceTime J ∘ t) :=
    fun i l m => ht.1.injective (reduceTime_inj p.hJ (u i) (u l) m)
  refine Multiset.nodup_add.mpr ⟨ms_nodup.mpr hs.injective,ms_nodup.mpr j,?_⟩
  refine Multiset.disjoint_left.mpr fun {v} g l => ?_
  unfold ms at g l
  rw [Multiset.map_map] at g l
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp g
  obtain ⟨r,_,hr⟩ := Multiset.mem_map.mp l
  exact avoid (a r) (Or.inr (Or.inr ⟨i,hi.trans hr.symm⟩))

theorem route (p : Place d J V) (o : Outer d J V S (lst s e))
    (hs : StrictMono s) (ht : t ∈ Sx V.t0 V.t1 n)
    (a : ∀ i, t i ∉ barred J S s) (b : ∀ y ∈ ms t f, inP V y.1 y.2) :
    ∃ ℓ, MixT d J V (lst s e) (lst t f) ℓ ∧ Clean J S ℓ ∧
      ∀ X, box d J V (batch s e X) (ms t f) = X ℓ := by
  obtain ⟨N,T,E,m,y⟩ := srt_ex (nodup p hs ht a e f)
  let B := lst T E
  have w : (B : Multiset Ev) = ms s e + (ms t f).map (reduceEv d J) :=
    (ms_list T E).symm.trans y
  have z : B.Perm (lst s e ++ (lst t f).map (reduceEv d J)) := by
    rw [← Multiset.coe_eq_coe,← Multiset.coe_add,w,ms_list,ms_list,Multiset.map_coe]
  have g : Srt B := srt_ofFn E m
  have j : ∀ r ∈ B, (0 < r.1 ∧ r.1 < J) ∧ r.1 ∉ S := by
    intro r hr
    rcases List.mem_append.mp (z.mem_iff.mp hr) with h₁|h₂
    · exact ⟨o.open_time _ h₁,o.clear _ h₁⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h₂
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    have l := avoid (a i)
    have h := reduceTime_rng p.hJ (t i)
    exact ⟨⟨lt_of_le_of_ne h.1 (fun e => l (Or.inl e.symm)),h.2⟩,fun a => l (Or.inr (Or.inl a))⟩
  refine ⟨B,⟨g,srt_ofFn f ht.1,o.free,?_,z⟩,
    ⟨fun _ x => (j _ x).1,fun _ x => (j _ x).2⟩,?_⟩
  · rw [ms_list] at b; exact b
  intro X
  rw [box,ind_t b,one_mul,batch,← w]
  exact sorted g

#print axioms copies_countable
#print axioms outer_ok
#print axioms barred_countable
#print axioms nodup
#print axioms route
end P84T.Wrap
