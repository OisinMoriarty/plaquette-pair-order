/-
H.8(b), specialization to C.8 and C.9 at g = 0. These first probe data
extend the exact PM, label, old potential, sample laws and guards of C_Defs.
The response of an old coefficient contains its own mark contribution.
-/
import FH.C86P_Average
import FH.C_Defs

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86P.Cube
open Classical

variable {M : PM} {V E : Type} {U : Pot M} {L : Label M 0} {F : C.Fam M 0}

/-- Real probe primitives of the interior proxy path, indexed also by
the chosen exterior and marks, and the prescribed exterior term. -/
structure Law (M : PM) (V E : Type) where
  proxy : M.Cb → M.Ext → M.Hist → ML M → Kernels V E
  wall : M.Cb → M.Ext → Boundary V

/-- A first coefficient for each exact old potential index. -/
structure Old (V E : Type) (U : Pot M) where
  val : U.ι → M.Hist → ML M → First V E

/-- Mark response of a label. Includes the actual minus proxy density
and any marked-event current. Dummy labels have zero mark response. -/
structure Coef (V E : Type) (L : Label M 0) where
  val : M.Hist → ML M → L.Θ₀ → L.Smp → First V E
  mark : M.Hist → ML M → L.Θ₀ → L.Smp → Kernels V E

abbrev Labels (V E : Type) (F : C.Fam M 0) := ∀ i : F.ι, Coef V E (F.lab i)

def Old.terms (P : Old V E U) (X : Finset M.Cell) (ω : M.Hist) (G : ML M) (i : U.ι) :
    First V E := if Disjoint (U.sup i) X then 0 else P.val i ω G

def Old.on (P : Old V E U) (X : Finset M.Cell) (ω : M.Hist) (G : ML M) : First V E :=
  First.total (P.terms X ω G)

variable (H : Law M V E) (P : Old V E U) (A : Coef V E L) {n : ℕ}

/-- At zero field the interior density against M.ker is 1. Its response
is evaluated on the glued history. Straddling factors are exterior. -/
def ordinary (Q : M.Cb) (e : M.Ext) (ω : M.Hist) (G : ML M) : First V E :=
  First.weight 1 (H.proxy Q e ω G) * (P.on (M.cells Q) ω G).exp

def dInt (Q : M.Cb) (e : M.Ext) : First V E :=
  First.mean (M.ker 0 Q ∅ e) (fun ω => ordinary H P Q e ω ∅)

def prior (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) : ℝ :=
  ∏ l ∈ Finset.univ.filter (· < i), (1 - M.I 0 (q.2 l) ω G)

/-- Read all earlier trials on the marked interior history. -/
def integrand (q : Tr M n) (i : Fin n) (e : M.Ext) (θ : L.Θ) (ω : M.Hist) : First V E :=
  ordinary H P (q.2 i) e ω (L.marks θ.1) *
    A.val ω (L.marks θ.1) θ.1 θ.2 * First.fixed (prior q i ω (L.marks θ.1))

def inner (q : Tr M n) (i : Fin n) (e : M.Ext) (θ : L.Θ) : First V E :=
  First.mean (M.ker 0 (q.2 i) (L.marks θ.1) e) (integrand H P A q i e θ)

def nInt (q : Tr M n) (i : Fin n) (e : M.Ext) : First V E :=
  First.mean L.π (inner H P A q i e)

def trial (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) : First V E :=
  let e := M.ext (q.2 i) ω G
  First.guarded (M.adm 0 (q.2 i) e) (nInt H P A q i e) (dInt H P (q.2 i) e)

def exclude (L : Label M 0) (R : ℝ) (G : ML M) (z : First V E) : First V E :=
  if M.has (M.B L.anchor (4*R)) G then 0 else z

def gain (R : ℝ) (ω : M.Hist) (G : ML M) : First V E :=
  exclude L R G (First.mean (M.trLaw L.anchor R (M.nT 0 R))
    fun q => ∑ i, trial H P A q i ω G)

variable [Fintype V] [Fintype E] (src dst : E → V)

def Old.Good (P : Old V E U) : Prop :=
  ∀ i ω G, Neutral src dst (P.val i ω G)

def Coef.Good (A : Coef V E L) : Prop :=
  ∀ ω G θ s, Covariant src dst (defect src dst (A.mark ω G θ s)) (A.val ω G θ s)

def CellLaw (K : Kernels V E) (c : Boundary V) : Prop :=
  ∀ g s t, 0 ≤ s → s ≤ t → t ≤ 1 → defect src dst K g s t = c g s t

/-- Inputs only on admitted records. The two boundary equations are for
unweighted microscopic kernels and are needed only on the indicated laws.
On the marked side, a zero base of a composite coefficient may still have
a nonzero derivative. Coef.Good handles it without logarithmic derivatives. -/
structure Inputs (q : Tr M n) (i : Fin n) (e : M.Ext) : Prop where
  den : (dInt H P (q.2 i) e).base ≠ 0
  dIntg : First.IntegrableAt (M.ker 0 (q.2 i) ∅ e) (fun ω => ordinary H P (q.2 i) e ω ∅)
  dOld : ∀ᵐ ω ∂M.ker 0 (q.2 i) ∅ e, First.SummableAt (P.terms (M.cells (q.2 i)) ω ∅)
  dWall : ∀ᵐ ω ∂M.ker 0 (q.2 i) ∅ e,
    CellLaw src dst (H.proxy (q.2 i) e ω ∅) (H.wall (q.2 i) e)
  nAux : First.IntegrableAt L.π (inner H P A q i e)
  nIntg : ∀ᵐ θ ∂L.π, First.IntegrableAt (M.ker 0 (q.2 i) (L.marks θ.1) e)
    (integrand H P A q i e θ)
  nOld : ∀ᵐ θ ∂L.π, ∀ᵐ ω ∂M.ker 0 (q.2 i) (L.marks θ.1) e,
    First.SummableAt (P.terms (M.cells (q.2 i)) ω (L.marks θ.1))
  nWall : ∀ᵐ θ ∂L.π, ∀ᵐ ω ∂M.ker 0 (q.2 i) (L.marks θ.1) e,
    (integrand H P A q i e θ ω).base ≠ 0 →
      CellLaw src dst (H.proxy (q.2 i) e ω (L.marks θ.1) + A.mark ω (L.marks θ.1) θ.1 θ.2)
        (H.wall (q.2 i) e)

variable {H P A src dst}

theorem Old.Good.on (hP : P.Good src dst) {X : Finset M.Cell} {ω : M.Hist} {G : ML M}
    (h : First.SummableAt (P.terms X ω G)) : Neutral src dst (P.on X ω G) := by
  refine neutral_total h fun i => ?_
  unfold Old.terms
  split
  · exact covariant_zero _ _ _
  · exact hP i ω G

theorem ordinary_covariant (H : Law M V E) (hP : P.Good src dst)
    {Q : M.Cb} (e : M.Ext) {ω : M.Hist} {G : ML M}
    (h : First.SummableAt (P.terms (M.cells Q) ω G)) :
    Covariant src dst (defect src dst (H.proxy Q e ω G)) (ordinary H P Q e ω G) :=
  (covariant_weight _ _ _ _).mul_neutral (hP.on h).exp

theorem den_boundary (hP : P.Good src dst)
    {q : Tr M n} {i : Fin n} {e : M.Ext} (h : Inputs H P A src dst q i e) :
    Covariant src dst (H.wall (q.2 i) e) (dInt H P (q.2 i) e) := by
  refine covariant_mean h.dIntg ?_
  filter_upwards [h.dOld, h.dWall] with ω ho hw
  exact (ordinary_covariant H hP e ho).congr hw

theorem num_boundary (hP : P.Good src dst) (hA : A.Good src dst)
    {q : Tr M n} {i : Fin n} {e : M.Ext} (h : Inputs H P A src dst q i e) :
    Covariant src dst (H.wall (q.2 i) e) (nInt H P A q i e) := by
  refine covariant_mean h.nAux ?_
  filter_upwards [h.nIntg, h.nOld, h.nWall] with θ hi ho hw
  refine covariant_mean hi ?_
  filter_upwards [ho, hw] with ω hs he
  have hh := ((ordinary_covariant H hP e hs).mul
      (hA ω (L.marks θ.1) θ.1 θ.2)).mul_neutral
      (neutral_fixed _ _ (prior q i ω (L.marks θ.1)))
  intro g s t h0 hst h1
  rw [show defect src dst (integrand H P A q i e θ ω).dir g s t = _
      from hh g s t h0 hst h1]
  change _ * (integrand H P A q i e θ ω).base = _
  by_cases hz : (integrand H P A q i e θ ω).base = 0
  · rw [hz, mul_zero, mul_zero]
  · have hm := he hz g s t h0 hst h1
    rw [defect_add] at hm
    simp only [Pi.add_apply, hm]

theorem trial_neutral (hP : P.Good src dst) (hA : A.Good src dst)
    {q : Tr M n} {i : Fin n} {ω : M.Hist} {G : ML M}
    (h : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
      Inputs H P A src dst q i (M.ext (q.2 i) ω G)) :
    Neutral src dst (trial H P A q i ω G) := by
  refine neutral_guarded _ fun ha => ?_
  exact ⟨_, num_boundary hP hA (h ha), den_boundary hP (h ha), (h ha).den⟩

theorem exclude_neutral (L : Label M 0) (R : ℝ) (G : ML M) {z : First V E}
    (h : Neutral src dst z) : Neutral src dst (exclude L R G z) := by
  unfold exclude
  split
  · exact covariant_zero _ _ _
  · exact h

theorem gain_neutral (hP : P.Good src dst) (hA : A.Good src dst)
    {R : ℝ} {ω : M.Hist} {G : ML M}
    (hi : First.IntegrableAt (M.trLaw L.anchor R (M.nT 0 R))
      fun q => ∑ i, trial H P A q i ω G)
    (h : ∀ᵐ q ∂M.trLaw L.anchor R (M.nT 0 R), ∀ i,
      M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
      Inputs H P A src dst q i (M.ext (q.2 i) ω G)) :
    Neutral src dst (gain H P A R ω G) := by
  refine exclude_neutral _ _ _ (neutral_mean hi ?_)
  filter_upwards [h] with q hq
  exact neutral_sum _ _ fun i _ => trial_neutral hP hA (hq i)

#print axioms Old.Good.on
#print axioms ordinary_covariant
#print axioms den_boundary
#print axioms num_boundary
#print axioms trial_neutral
#print axioms exclude_neutral
#print axioms gain_neutral
end FH.C86P.Cube
