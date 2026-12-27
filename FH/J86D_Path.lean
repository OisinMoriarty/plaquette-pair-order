/-
Comparison with the supplied HR.Path and HR.H_6. This file does not prove H.6.
The linear time diameter there bounds the cyclic diameter here. Distinct
labels over one physical support are charged before deduplicating it.
-/
import FH.J86D_Book
import FH.HR_Path
import FH.HX_I15
open FH.HI FH.HR
noncomputable section
namespace FH.J86
variable {L J : ℕ} {α : Type*}

theorem tdist_le (s t : Fin J) : tdist s t ≤ max (s.val - t.val) (t.val - s.val) := by
  haveI : NeZero J := ⟨by have := t.isLt; omega⟩
  have h := HX.rep_min (L := J) ((s.val : ℤ) - (t.val : ℤ))
  push_cast at h
  exact h.trans (by omega)

def cellDist (x y : Cell L J) : ℕ := max (dinf (x.1 - y.1)) (tdist x.2 y.2)

def radius (X : Finset (Cell L J)) : ℕ := X.sup fun x => X.sup fun y => cellDist x y

theorem cellDist_le {X : Finset (Cell L J)} {x y : Cell L J} (hx : x ∈ X) (hy : y ∈ X) :
    cellDist x y ≤ radius X :=
  (Finset.le_sup (f := cellDist x) hy).trans
    (Finset.le_sup (f := fun u => X.sup (cellDist u)) hx)

/-- A choice of center is sufficient. Neither translation invariance nor
uniqueness of a support for a given site is used. -/
def canonical (X : α → Finset (Cell L J)) (hne : ∀ a, (X a).Nonempty)
    (m : α → ℝ) (hm : ∀ a, 0 ≤ m a) : Book L J α where
  X := X
  center a := Classical.choose (hne a)
  mem a := Classical.choose_spec (hne a)
  r a := radius (X a)
  space _ _ hx _ hy := (le_max_left _ _).trans (cellDist_le hx hy)
  time _ _ hx _ hy := (le_max_right _ _).trans (cellDist_le hx hy)
  mass := m
  nonneg := hm

def raw (x : Cell L J) : HI.Site L × ℕ := (x.1, x.2.val)
theorem raw_inj : Function.Injective (raw (L := L) (J := J)) := by
  intro x y h
  have hh := Prod.mk.inj h
  exact Prod.ext hh.1 (Fin.ext hh.2)

def liftX (X : Finset (Cell L J)) : Finset (HI.Site L × ℕ) := X.image raw
theorem liftX_inj : Function.Injective (liftX (L := L) (J := J)) :=
  Finset.image_injective raw_inj

def rawDist (x y : HI.Site L × ℕ) : ℕ :=
  max (dinf (x.1 - y.1)) (max (x.2 - y.2) (y.2 - x.2))

def rawRadius (S : Finset (HI.Site L × ℕ)) : ℕ :=
  S.sup fun x => S.sup fun y => rawDist x y

theorem radius_le (X : Finset (Cell L J)) : radius X ≤ rawRadius (liftX X) := by
  refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
  have h : cellDist x y ≤ rawDist (raw x) (raw y) :=
    max_le_max le_rfl (tdist_le x.2 y.2)
  have hx' : raw x ∈ liftX X := Finset.mem_image_of_mem raw hx
  have hy' : raw y ∈ liftX X := Finset.mem_image_of_mem raw hy
  exact h.trans ((Finset.le_sup (f := rawDist (raw x)) hy').trans
    (Finset.le_sup (f := fun z => (liftX X).sup (rawDist z)) hx'))

/-- Exactly the i=0 estimate from HR.H_6 at a fixed point. -/
def JetAt (Q : HR.Path L) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ (z : HI.Site L × ℕ) (S : Finset (Finset (HI.Site L × ℕ))),
    (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (rawRadius X : ℝ))^k * Q.jet X ≤ δ

/-- This only charges nonempty fibres. Jets on unused supports play no role. -/
structure Refinement (Q : HR.Path L) (B : Book L Q.J α) : Prop where
  radius : ∀ a, B.r a ≤ rawRadius (liftX (B.X a))
  charge : ∀ (S : Finset (HI.Site L × ℕ)) (s : Finset α), s.Nonempty →
    (∀ a ∈ s, liftX (B.X a) = S) → ∑ a ∈ s, B.mass a ≤ Q.jet S

theorem canonical_refines (Q : HR.Path L) (X : α → Finset (Cell L Q.J))
    (hne : ∀ a, (X a).Nonempty) (hinj : Function.Injective X)
    (m : α → ℝ) (hm : ∀ a, 0 ≤ m a) (hle : ∀ a, m a ≤ Q.jet (liftX (X a))) :
    Refinement Q (canonical X hne m hm) := by
  refine ⟨fun a => radius_le _, ?_⟩
  intro S s hs hall
  obtain ⟨a, ha⟩ := hs
  have he : liftX (X a) = S := hall a ha
  rw [Finset.sum_eq_single_of_mem a ha, ← he]
  · exact hle a
  · intro b hb hn
    exact (hn (hinj (liftX_inj ((hall b hb).trans he.symm)))).elim

/-- Group only after summing all the labelled masses over a given support. -/
theorem JetAt.h8 {Q : HR.Path L} {B : Book L Q.J α} {k : ℕ} {δ : ℝ}
    (h : JetAt Q k δ) (hr : Refinement Q B) : B.H8 k δ := by
  intro z s
  rw [← Finset.sum_filter]
  let g (a : α) := liftX (B.X a)
  let t := s.filter fun a => z ∈ B.X a
  have hg (a : α) (ha : a ∈ t) : g a ∈ t.image g := Finset.mem_image_of_mem g ha
  have hh : ∀ S ∈ t.image g, raw z ∈ S := by
    intro S hS
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_image_of_mem raw (Finset.mem_filter.mp ha).2
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  refine le_trans (Finset.sum_le_sum ?_) (h _ _ hh)
  intro S hS
  have he (a : α) (ha : a ∈ t.filter fun b => g b = S) : liftX (B.X a) = S :=
    (Finset.mem_filter.mp ha).2
  obtain ⟨a, ha, hga⟩ := Finset.mem_image.mp hS
  have hn : (t.filter fun b => g b = S).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨ha,hga⟩⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr.charge S _ hn he)
    (by positivity : 0 ≤ (1 + (rawRadius S : ℝ)) ^ k))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_right ?_ (B.nonneg b)
  refine pow_le_pow_left₀ (B.w_nonneg b) ?_ k
  rw [← he b hb]
  exact add_le_add le_rfl (Nat.cast_le.mpr (hr.radius b))

/-- No change to the order of constants in the supplied H.6. -/
theorem h8_of_H6 {D : HI.Local} {Q : HR.Fam} {νt rh μs c Cβ : ℝ}
    (h : HR.H_6 D Q νt rh μs c Cβ) :
    ∃ D1 : ℝ, ∀ k : ℕ, ∃ Ck > 0, ∃ (Rm : ℝ) (e1 : ℝ → ℝ) (L1 : ℝ → ℕ),
      (∀ R, 0 < e1 R) ∧ ∀ p, HR.Dom D μs c Cβ Rm e1 L1 p →
        ∀ {α : Type*} (B : Book p.L (Q p).J α), Refinement (Q p) B →
          B.H8 k (HR.dlt Ck D1 νt rh p.R₀ 0 k) := by
  obtain ⟨D1, h1⟩ := h
  refine ⟨D1, fun k => ?_⟩
  obtain ⟨Ck, hC, Rm, e, L1, he, hk⟩ := h1 k
  refine ⟨Ck,hC,Rm,e,L1,he,?_⟩
  intro p hp α B hb
  have hat : JetAt (Q p) k (HR.dlt Ck D1 νt rh p.R₀ 0 k) :=
    fun z S hS => hk p hp 0 z S fun X hX => ⟨hS X hX, Nat.zero_le _⟩
  exact hat.h8 hb

theorem clock_eq {τ β : ℝ} (ht : 0 < τ) (he : β = τ * (J : ℝ)) :
    (J : ℝ) = τ⁻¹ * β := by
  rw [he, inv_mul_cancel_left₀ ht.ne']

/-- Allowed specifies a clock length but does not identify it with Path.J.
The latter identification must come from the law being used. -/
theorem clock_of_allowed {τ β : ℝ} (h : HI.Allowed τ L β) :
    ∃ J : ℕ, (∃ k : ℕ, 0 < k ∧ J = 2 * L * k) ∧ β = τ * (J : ℝ) := by
  obtain ⟨k,hk,he⟩ := h
  refine ⟨2 * L * k, ⟨k,hk,rfl⟩, ?_⟩
  push_cast
  exact he

end FH.J86

#print axioms FH.J86.tdist_le
#print axioms FH.J86.cellDist_le
#print axioms FH.J86.raw_inj
#print axioms FH.J86.liftX_inj
#print axioms FH.J86.radius_le
#print axioms FH.J86.canonical_refines
#print axioms FH.J86.JetAt.h8
#print axioms FH.J86.h8_of_H6
#print axioms FH.J86.clock_eq
#print axioms FH.J86.clock_of_allowed
