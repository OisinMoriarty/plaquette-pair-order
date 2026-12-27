/-
H.8(a). The labelled lift of the actual C.8 and C.9 data at g = 0.
No trial, record, law, exclusion or indicator is changed. Zero coefficient
identities below use exactly FH.C.Dint, Nint, GAi, GA and Vpot.
-/
import FH.C86Z_Ward
import FH.C_Defs

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.W13 FH.W13.Slot FH.C

variable {M : PM} {α : Type} {U V : Pot M} {F : Fam M 0} {L : Label M 0}
  {n : ℕ} {y : Fld}

structure InnerJ (α : Type) (M : PM) where
  wi : M.Cb → M.Hist → Jet α

structure PotJ (α : Type) (U : Pot M) where
  val : U.ι → M.Hist → ML M → Jet α

structure LabelJ (α : Type) (L : Label M 0) where
  val : M.Hist → ML M → L.Θ₀ → L.Smp → Jet α

structure FamJ (α : Type) (F : Fam M 0) where
  lab : ∀ a, LabelJ α (F.lab a)

structure StateJ (α : Type) (s : Pot M × Fam M 0) where
  pot : PotJ α s.1
  fam : FamJ α s.2

def PotJ.zero (M : PM) : PotJ α (Pot.zero M) := ⟨fun a => Empty.elim a⟩

def PotJ.add (P : PotJ α U) (Q : PotJ α V) : PotJ α (U.add V) :=
  ⟨Sum.elim P.val Q.val⟩

def PotJ.read (P : PotJ α U) (X : Finset M.Cell) (ω : M.Hist) (G : ML M) (a : U.ι) : Jet α :=
  if Disjoint (U.sup a) X then 0 else P.val a ω G

def PotJ.on (P : PotJ α U) (X : Finset M.Cell) (ω : M.Hist) (G : ML M) : Jet α :=
  sumJ (P.read X ω G)

/-- The indicator of all earlier failures is evaluated on the marked
interior history. -/
def earlier (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) : ℂ :=
  ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I 0 (q.2 l) ω G : ℝ) : ℂ)

def excludeJ (L : Label M 0) (R : ℝ) (G : ML M) (A : Jet α) : Jet α :=
  if M.has (M.B L.anchor (4 * R)) G then 0 else A

variable [Fintype α]

section definitions
variable (W : InnerJ α M) (P : PotJ α U) (K : LabelJ α L)

def insideJ (Q : M.Cb) (G : ML M) (ω : M.Hist) : Jet α :=
  W.wi Q ω * expJ (P.on (M.cells Q) ω G)

def markedJ (q : Tr M n) (i : Fin n) (θ : L.Θ) (ω : M.Hist) : Jet α :=
  insideJ W P (q.2 i) (L.marks θ.1) ω * K.val ω (L.marks θ.1) θ.1 θ.2 *
    Jet.base (earlier q i ω (L.marks θ.1))

def denJ (Q : M.Cb) (e : M.Ext) : Jet α :=
  intJ (M.ker 0 Q ∅ e) (insideJ W P Q ∅)

def innerNumJ (q : Tr M n) (i : Fin n) (e : M.Ext) (θ : L.Θ) : Jet α :=
  intJ (M.ker 0 (q.2 i) (L.marks θ.1) e) (markedJ W P K q i θ)

def numJ (q : Tr M n) (i : Fin n) (e : M.Ext) : Jet α :=
  intJ L.π (innerNumJ W P K q i e)

def trialJ (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) : Jet α :=
  let e := M.ext (q.2 i) ω G
  ratioJ (M.adm 0 (q.2 i) e) (numJ W P K q i e) (denJ W P (q.2 i) e)

def triesJ (ω : M.Hist) (G : ML M) (q : Tr M n) : Jet α :=
  ∑ i, trialJ W P K q i ω G

def correctionJ (R : ℝ) (ω : M.Hist) (G : ML M) : Jet α :=
  excludeJ L R G (intJ (M.trLaw L.anchor R (M.nT 0 R)) (triesJ W P K ω G))

def newPotJ (H : FamJ α F) (R : ℝ) (b j : ℕ) : PotJ α (Vpot U F R b j) :=
  ⟨fun a => correctionJ W P (H.lab a.1) R⟩

def resJ (H : FamJ α F) (R : ℝ) (b j : ℕ) (Q : M.Cb) (ω : M.Hist) (G : ML M) : Jet α :=
  1 - expJ (-(newPotJ W P H R b j).on (M.cells Q) ω G)

end definitions

/-- Agreement with the existing scalar definitions is a separate
question from integrability or the identities for mixed responses. -/
def InnerJ.Proj (W : InnerJ α M) (y : Fld) : Prop :=
  ∀ Q ω, Jet.zeroProbe (W.wi Q ω) = M.wi Q y ω

def PotJ.Proj (P : PotJ α U) (y : Fld) : Prop :=
  ∀ a ω G, Jet.zeroProbe (P.val a ω G) = U.val a ω G y

def LabelJ.Proj (K : LabelJ α L) (y : Fld) : Prop :=
  ∀ ω G θ s, Jet.zeroProbe (K.val ω G θ s) = L.f ω G θ s y

def FamJ.Proj (H : FamJ α F) (y : Fld) : Prop := ∀ a, (H.lab a).Proj y

variable {W : InnerJ α M} {P : PotJ α U} {K : LabelJ α L} {H : FamJ α F}

@[simp] theorem zero_sumJ {ι : Type*} (f : ι → Jet α) :
    Jet.zeroProbe (sumJ f) = ∑' i, Jet.zeroProbe (f i) := rfl

@[simp] theorem zero_intJ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → Jet α) :
    Jet.zeroProbe (intJ μ f) = ∫ ω, Jet.zeroProbe (f ω) ∂μ := rfl

theorem PotJ.Proj.on (h : P.Proj y) (X ω G) :
    Jet.zeroProbe (P.on X ω G) = U.on X y ω G := by
  rw [PotJ.on, zero_sumJ, Pot.on]
  refine tsum_congr fun a => ?_
  unfold PotJ.read
  split
  · exact map_zero _
  · exact h _ _ _

theorem proj_inside (hw : W.Proj y) (hu : P.Proj y) (Q G ω) :
    Jet.zeroProbe (insideJ W P Q G ω) = M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω G) := by
  rw [insideJ, map_mul, hw, zero_expJ, hu.on]

theorem proj_den (hw : W.Proj y) (hu : P.Proj y) (Q e) :
    Jet.zeroProbe (denJ W P Q e) = Dint (g := 0) U y Q e := by
  simp only [denJ, zero_intJ, proj_inside hw hu, Dint]

theorem proj_num (hw : W.Proj y) (hu : P.Proj y) (hk : K.Proj y) (q : Tr M n) (i : Fin n) (e) :
    Jet.zeroProbe (numJ W P K q i e) = Nint U L y q i e := by
  simp only [numJ, zero_intJ, innerNumJ, markedJ, map_mul, proj_inside hw hu,
    hk _ _ _ _, Jet.zeroProbe_base, earlier, Nint]

theorem proj_trial (hw : W.Proj y) (hu : P.Proj y) (hk : K.Proj y)
    (q : Tr M n) (i : Fin n) (ω G) :
    Jet.zeroProbe (trialJ W P K q i ω G) = GAi U L y q i ω G := by
  simp only [trialJ, zero_ratioJ, proj_den hw hu, proj_num hw hu hk, GAi]

theorem proj_exclude (L : Label M 0) (R : ℝ) (ω G) (A : Jet α) :
    Jet.zeroProbe (excludeJ L R G A) = excl L R ω G (Jet.zeroProbe A) := by
  unfold excludeJ excl
  split <;> simp

theorem proj_correction (hw : W.Proj y) (hu : P.Proj y) (hk : K.Proj y) (R ω G) :
    Jet.zeroProbe (correctionJ W P K R ω G) = GA U L R y ω G := by
  rw [correctionJ, proj_exclude L R ω]
  simp only [zero_intJ, triesJ, map_sum, proj_trial hw hu hk, GA]

theorem proj_newPot (hw : W.Proj y) (hu : P.Proj y) (hf : H.Proj y) (R b j) :
    (newPotJ W P H R b j).Proj y :=
  fun a ω G => proj_correction hw hu (hf a.1) R ω G

theorem proj_res (hw : W.Proj y) (hu : P.Proj y) (hf : H.Proj y) (R b j Q ω G) :
    Jet.zeroProbe (resJ W P H R b j Q ω G) = resF U F R b j Q y ω G := by
  rw [resJ, map_sub, map_one, zero_expJ, map_neg, (proj_newPot hw hu hf R b j).on]
  rfl

#print axioms zero_sumJ
#print axioms zero_intJ
#print axioms PotJ.Proj.on
#print axioms proj_inside
#print axioms proj_den
#print axioms proj_num
#print axioms proj_trial
#print axioms proj_exclude
#print axioms proj_correction
#print axioms proj_newPot
#print axioms proj_res
end FH.C86Z
