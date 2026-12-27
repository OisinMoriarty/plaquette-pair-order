/-
H.8(b), transfer of a bare list plus conserved corrections to the precise
HR.Path data used by Q84M. Identification with any model's chosen
representatives of B and C is explicit, simultaneous, and only on [0,1].
-/
import FH.C86P_Events

open MeasureTheory Filter Topology FH.HI FH.HR FH.Q84M
noncomputable section
namespace FH.C86P
variable {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
  {src dst : E → V} {K K' : Kernels V E}

/-- Linear in the two first kernels for any fixed row and pair of times. -/
def defectL (src dst : E → V) (g : V → ℝ) (s t : ℝ) : Kernels V E →ₗ[ℝ] ℝ where
  toFun K := defect src dst K g s t
  map_add' K U := by
    simp only [defect, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      add_sub_add_comm, mul_add, Finset.sum_add_distrib]
  map_smul' r K := by
    simp only [defect, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← mul_sub, mul_sub r (∑ x, g x * (K.1 x t - K.1 x s)),
      Finset.mul_sum]
    congr 1
    all_goals exact Finset.sum_congr rfl fun _ _ => by ring

@[simp] theorem defect_zero (src dst : E → V) (g : V → ℝ) (s t : ℝ) :
    defect src dst 0 g s t = 0 := map_zero (defectL src dst g s t)

theorem defect_add (src dst : E → V) (K U : Kernels V E) (g : V → ℝ) (s t : ℝ) :
    defect src dst (K + U) g s t = defect src dst K g s t + defect src dst U g s t :=
  map_add (defectL src dst g s t) K U

theorem defect_smul (src dst : E → V) (r : ℝ) (K : Kernels V E)
    (g : V → ℝ) (s t : ℝ) :
    defect src dst (r • K) g s t = r * defect src dst K g s t :=
  map_smul (defectL src dst g s t) r K

theorem conserves_zero (src dst : E → V) : Conserves src dst 0 :=
  fun g s t _ _ _ => defect_zero src dst g s t

theorem Conserves.add (h : Conserves src dst K) (h' : Conserves src dst K') :
    Conserves src dst (K + K') := by
  intro g s t hs hst ht
  rw [defect_add, h g s t hs hst ht, h' g s t hs hst ht, add_zero]

theorem Conserves.smul (h : Conserves src dst K) (r : ℝ) : Conserves src dst (r • K) := by
  intro g s t hs hst ht
  rw [defect_smul, h g s t hs hst ht, mul_zero]

theorem conserves_sum {ι : Type*} (I : Finset ι) (A : ι → Kernels V E)
    (h : ∀ i ∈ I, Conserves src dst (A i)) : Conserves src dst (∑ i ∈ I, A i) := by
  intro g s t hs hst ht
  change defectL src dst g s t (∑ i ∈ I, A i) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi g s t hs hst ht

def pull (v : V' → V) (e : E' → E) (K : Kernels V E) : Kernels V' E' :=
  (fun x => K.1 (v x), fun i => K.2 (e i))

/-- For an edge and vertex equivalence, it suffices to identify the two
ordered endpoints. No multiplicity or orientation factor is hidden here. -/
theorem Conserves.reindex (h : Conserves src dst K)
    (src' dst' : E' → V') (v : V' ≃ V) (e : E' ≃ E)
    (hs : ∀ i, v (src' i) = src (e i)) (ht : ∀ i, v (dst' i) = dst (e i)) :
    Conserves src' dst' (pull v e K) := by
  intro g s t h0 hst h1
  have hh := h (g ∘ v.symm) s t h0 hst h1
  unfold defect at hh
  rw [← Equiv.sum_comp v, ← Equiv.sum_comp e] at hh
  simpa only [Function.comp_apply, ← hs, ← ht, Equiv.symm_apply_apply, defect, pull] using hh

/-- Equality only at sample and primitive coordinates within this cell. -/
def SameCell (K U : Kernels V E) : Prop :=
  ∀ t, 0 ≤ t → t ≤ 1 → (∀ x, K.1 x t = U.1 x t) ∧ (∀ e, K.2 e t = U.2 e t)

theorem Conserves.congr (h : Conserves src dst K) (he : SameCell K K') :
    Conserves src dst K' := by
  intro g s t hs hst ht
  obtain ⟨bs, cs⟩ := he s hs (hst.trans ht)
  obtain ⟨bt, ct⟩ := he t (hs.trans hst) ht
  simpa only [defect, bs, bt, cs, ct] using h g s t hs hst ht

variable {L : ℕ} [NeZero L] {Q : HR.Path L} {k : ℕ}

def cell (Q : HR.Path L) (k : ℕ) (ω : Q.Ω) : Kernels (Site L) (Link L) :=
  (fun x t => Q.B x k t ω, fun i t => Q.C i k t ω)

theorem conservation_iff (Q : HR.Path L) (k : ℕ) (ω : Q.Ω) (g : Site L → ℝ)
    (s t : ℝ) :
    ConservationAt Q k g s t ω ↔ defect Link.fst Link.snd (cell Q k ω) g s t = 0 :=
  sub_eq_zero.symm

/-- This implication really uses a common full-measure set. -/
theorem simultaneous_of_conserves
    (h : ∀ᵐ ω ∂Q.ℙ, Conserves Link.fst Link.snd (cell Q k ω)) : Simultaneous Q k := by
  intro g
  filter_upwards [h] with ω hω
  intro s t hs hst ht
  exact (conservation_iff Q k ω g s t).2 (hω g s t hs hst ht)

/-- A first, modular interface. The correction clause is discharged for
the first-variation recursion separately. -/
def Decomposition (Q : HR.Path L) (k : ℕ) : Prop :=
  ∀ᵐ ω ∂Q.ℙ, ∃ (q : Site L → ℝ) (l : List (Event (Site L) (Link L)))
      (U : Kernels (Site L) (Link L)),
    (∀ a ∈ l, a.Local Link.fst Link.snd) ∧ Conserves Link.fst Link.snd U ∧
    SameCell (bare q l + U) (cell Q k ω)

theorem Decomposition.common (h : Decomposition Q k) :
    ∀ᵐ ω ∂Q.ℙ, Conserves Link.fst Link.snd (cell Q k ω) := by
  filter_upwards [h] with ω hω
  obtain ⟨q, l, U, he, hU, hc⟩ := hω
  exact ((bare_conserves Link.fst Link.snd q l he).add hU).congr hc

theorem Decomposition.simultaneous (h : Decomposition Q k) : Simultaneous Q k :=
  simultaneous_of_conserves h.common

theorem Decomposition.timeInput (h : Decomposition Q k) : TimeInput Q k :=
  Or.inl h.simultaneous

/-- The existing HR.H_8b quantifies over every k, even outside [0,J). -/
theorem H8b_of_decomposition {P : Fam} (h : ∀ p k, Decomposition (P p) k) : H_8b P := by
  intro p g k s t hs hst ht
  filter_upwards [(h p k).simultaneous g] with ω hω
  exact hω s t hs hst ht

#print axioms defectL
#print axioms defect_zero
#print axioms defect_add
#print axioms defect_smul
#print axioms conserves_zero
#print axioms Conserves.add
#print axioms Conserves.smul
#print axioms conserves_sum
#print axioms Conserves.reindex
#print axioms Conserves.congr
#print axioms conservation_iff
#print axioms simultaneous_of_conserves
#print axioms Decomposition.common
#print axioms Decomposition.simultaneous
#print axioms Decomposition.timeInput
#print axioms H8b_of_decomposition
end FH.C86P
