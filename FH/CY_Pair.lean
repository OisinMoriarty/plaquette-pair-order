/-
Pair active flags by equal trial lists and require coefficient control only with the correct nearby markers.
-/
import FH.CY_Stable
import FH.CN_IsoL
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M 0} {L : Label M g} {L' : Label M 0}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}
variable {D : Domain M} {strict : Bool} {c₀ : ℝ} {m : ℕ}
  {a b : M.Pt} {q : Tr M n} {q' : Tr M m}

def Twin (a : M.Pt) (R : ℝ) {n m : ℕ} (q : Tr M n) (q' : Tr M m) : Prop :=
  n = m ∧ HEq q q' ∧ TCl a R q

theorem Twin.same (r : Twin a R q q') (f : ∀ {m : ℕ}, Tr M m → ℂ) : f q = f q' := by
  obtain ⟨e,h,_⟩ := r
  subst m
  rw [eq_of_heq h]

def Flags (e : L.nF ≃ L'.nF) (s : L.Smp) (s' : L'.Smp) : Prop :=
  ∀ k, Twin (L.x (e.symm k)) (L.r (e.symm k)) (s (e.symm k)) (s' k)

structure Shape (e : L.nF ≃ L'.nF) : Prop where
  x : ∀ k, L.x (e.symm k) = L'.x k
  r : ∀ k, L.r (e.symm k) = L'.r k
  n : ∀ k, M.nT g (L.r (e.symm k)) = M.nT 0 (L'.r k)

structure Pair (D : Domain M) (δ : ℝ) (y : Fld) (strict : Bool) (L : Label M g) (L' : Label M 0) : Prop where
  S : L.S = L'.S
  m : L.m = L'.m
  A : L.A = L'.A
  A0 : 0 ≤ L.A
  law : ∃ (r : L.Θ₀ → L'.Θ₀ → Prop) (e : L.nF ≃ L'.nF), TrC L.π₀ L'.π₀ r ∧ Shape (L:=L) (L':=L') e ∧
    ∀ θ θ', r θ θ' → L.marks θ = L'.marks θ' ∧ ∀ s s', Flags (L:=L) (L':=L') e s s' →
      ∀ ω G, D.good L.S ω G → (strict = true → Only (M:=M) L.S G (L.marks θ)) →
        ‖L.f ω G θ s y - L'.f ω G θ' s' y‖ ≤ L.A * (L.m * δ)

theorem Pair.grow (h : Pair D δ y strict L L') (k : δ ≤ E) : Pair D E y strict L L' := by
  obtain ⟨r,e,l,u,f⟩ := h.law
  refine ⟨h.S,h.m,h.A,h.A0,r,e,l,u,fun θ θ' q => ⟨(f θ θ' q).1,?_⟩⟩
  exact fun s s' a ω G p b => ((f θ θ' q).2 s s' a ω G p b).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _)) h.A0)

theorem Pair.anchor (h : Pair D δ y strict L L') : L.anchor = L'.anchor := congrArg M.bary h.S

theorem Pair.elig (h : Pair D δ y strict L L') : Elig W L ↔ Elig W L' := by
  unfold Elig;rw [h.m]

theorem Pair.fsum (h : Pair D δ y strict L L') : L.fsum = L'.fsum := by
  obtain ⟨_,e,_,u,_⟩ := h.law
  unfold Label.fsum
  exact (Fintype.sum_equiv e.symm _ _ (fun k => by rw [u.r])).symm

theorem Pair.dAeq (h : Pair D δ y strict L L') : dA R c₀ L = dA R c₀ L' := by
  unfold dA Label.book;rw [h.A,h.fsum]

theorem Pair.tS (h : Pair D δ y strict L L') : C.tS R W L = C.tS R W L' := by
  unfold C.tS;rw [h.anchor,h.S,if_congr h.elig rfl rfl]

structure PairF (D : Domain M) (δ : ℝ) (y : Fld) (F : Fam M g) (F' : Fam M 0) where
  e : F.ι ≃ F'.ι
  lab : ∀ a, Pair D δ y true (F.lab a) (F'.lab (e a))

#print axioms Pair.dAeq
end FH.CY
