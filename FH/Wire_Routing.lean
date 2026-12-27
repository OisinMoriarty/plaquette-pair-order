/-
A finite routing problem on the torus. Count parallel edges at the time
they are specified, and keep the parity bit independent of the integer
flow. Physical markers must be touched even when both changes vanish.
-/
import FH.Marks_Spn
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

abbrev Qty := ℤ × ZMod 2
abbrev MapQ (d J : ℕ) := MkB d J → Qty
abbrev Time (J : ℕ) := {u : ℝ // 0 < u ∧ u < J}

def atV (p : MkB d J) : Qty →+ MapQ d J where
  toFun c m := if p = m then c else 0
  map_zero' := by ext x <;> simp
  map_add' c e := by funext x;by_cases h : p = x <;> simp [h]

omit [NeZero d] [NeZero J] in
@[simp] theorem atV_apply (p : MkB d J) (c : Qty) (m : MkB d J) :
    atV p c m = if p = m then c else 0 := rfl

inductive Link (d J : ℕ) [NeZero d] [NeZero J] : MkB d J → MkB d J → Prop where
  | spoke (x : Sl d) (t : Time J) (a b : Letter) (s : ℤ) (χ : Bool) :
      Link d J (.ps x (tj J (lvl χ t.1))) (.un x t a b s)
  | cross (x y : Sl d) (j : Fin J) (h : nbS d x y) :
      Link d J (.ps x j) (.ps y j)
  | rise (x : Sl d) (j : Fin J) :
      Link d J (.ps x j) (.ps x (tj J ((j:ℕ)+1)))

structure Leg (d J : ℕ) where
  p : MkB d J
  q : MkB d J
  c : Qty

def Leg.ok (G : Finset (MkB d J)) (a : Leg d J) :=
  a.p ∈ G ∧ a.q ∈ G ∧ Link d J a.p a.q

def Leg.fee (a : Leg d J) := max 1 a.c.1.natAbs
def Leg.net (a : Leg d J) := atV a.q a.c - atV a.p a.c

def Route (G M : Finset (MkB d J)) (f : MapQ d J) (k : ℕ) : Prop :=
  ∃ l : List (Leg d J), (∀ a ∈ l, Leg.ok G a) ∧
    (∀ m ∈ M, ∃ a ∈ l, a.p = m ∨ a.q = m) ∧
    (l.map Leg.net).sum = f ∧ (l.map Leg.fee).sum ≤ k

variable {M M' : Finset (MkB d J)} {f g : MapQ d J} {k n : ℕ}

theorem zero_route (G : Finset (MkB d J)) : Route G ∅ 0 0 :=
  ⟨[],by simp,by simp,by simp,by simp⟩

theorem route_one {p q : MkB d J} (hp : p ∈ G) (hq : q ∈ G)
    (he : Link d J p q) (c : Qty) (h : M ⊆ {p,q}) :
    Route G M (atV q c - atV p c) (max 1 c.1.natAbs) := by
  refine ⟨[⟨p,q,c⟩],?_,?_,?_,?_⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨hp,hq,he⟩
  · intro m hm
    refine ⟨_,List.mem_singleton.mpr rfl,?_⟩
    rcases Finset.mem_insert.mp (h hm) with h'|h'
    · exact .inl h'.symm
    · exact .inr (Finset.mem_singleton.mp h').symm
  · simp [Leg.net]
  · simp [Leg.fee]

theorem Route.add (h : Route G M f k) (h' : Route G M' g n) :
    Route G (M ∪ M') (f + g) (k+n) := by
  obtain ⟨l,hl,hm,hf,hk⟩ := h
  obtain ⟨r,hr,ht,hg,hn⟩ := h'
  refine ⟨l ++ r,?_,?_,?_,?_⟩
  · exact fun a ha => (List.mem_append.mp ha).elim (hl a) (hr a)
  · intro m hm'
    rcases Finset.mem_union.mp hm' with u|u
    · obtain ⟨a,ha,he⟩ := hm m u
      exact ⟨a,List.mem_append_left _ ha,he⟩
    · obtain ⟨a,ha,he⟩ := ht m u
      exact ⟨a,List.mem_append_right _ ha,he⟩
  · rw [List.map_append,List.sum_append,hf,hg]
  · rw [List.map_append,List.sum_append];exact Nat.add_le_add hk hn

theorem Route.extend {G' : Finset (MkB d J)} (h : Route G M f k) (hs : G ⊆ G') :
    Route G' M f k := by
  obtain ⟨l,hl,hm,hf,hk⟩ := h
  exact ⟨l,fun a ha => ⟨hs (hl a ha).1,hs (hl a ha).2.1,(hl a ha).2.2⟩,hm,hf,hk⟩

theorem Route.convert (h : Route G M f k) (hs : M' ⊆ M) (he : f = g) (hb : k ≤ n) :
    Route G M' g n := by
  obtain ⟨l,hl,hm,hf,hk⟩ := h
  exact ⟨l,hl,fun _ h => hm _ (hs h),hf.trans he,hk.trans hb⟩

theorem route_sum {ι : Type*} {I : Finset ι} {A : ι → Finset (MkB d J)}
    {F : ι → MapQ d J} {K : ι → ℕ} (h : ∀ i ∈ I, Route G (A i) (F i) (K i)) :
    Route G (I.biUnion A) (∑ i ∈ I, F i) (∑ i ∈ I, K i) := by
  induction I using Finset.induction_on with
  | empty => simpa using zero_route G
  | insert i I hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem route_cost {ι : Type*} {I : Finset ι} {F : ι → MapQ d J} {K : ι → ℕ}
    (h : ∀ i ∈ I, Route G ∅ (F i) (K i)) :
    Route G ∅ (∑ i ∈ I, F i) (∑ i ∈ I, K i) := by
  exact (route_sum (A:=fun _ => ∅) h).convert (Finset.empty_subset _) rfl le_rfl
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.route_sum
#print axioms FH.RiskH.Wire.route_one

