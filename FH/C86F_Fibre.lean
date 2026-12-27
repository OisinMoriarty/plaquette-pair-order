/-
The very same full potential fibre used for H.8(a) has H.8(b) on its
labelled first derivatives. Read endpoints at any two chosen finite labels.
-/
import FH.C86F_MatchStage
import FH.C86Z_Induction
import FH.C86P_Finite

open FH.W13 FH.C86P FH.C86P.Cube FH.C86Z FH.C
noncomputable section
namespace FH.C86F
open Classical
variable {α V E : Type} {M : PM} {U : Pot M} {F : C.Fam M 0}

/-- The two endpoints need not be consecutive in a partition. -/
structure Ends (α V E : Type) where
  i : Fin 4
  v : Bool → V → α
  z : Bool → E → α

def Ends.samples (d : Ends α V E) (A : Jet α) (r : Bool) (x : V) :=
  (singletonCF d.i (d.v r x) A).re

def Ends.currents (d : Ends α V E) (A : Jet α) (r : Bool) (e : E) :=
  (singletonCF d.i (d.z r e) A).im

def Ends.leg (d : Ends α V E) (s t : ℝ) (r : Bool) (a : V ⊕ E) : Pick α V E :=
  ⟨d.i, Sum.elim (d.v r) (d.z r) a, a, if r then t else s⟩

variable [Fintype α] {k : Pick α V E} {P : PotJ α U} {A : Old V E U}

def realFibre (A : Old V E U) (pick : U.ι → Prop) (ω : M.Hist) (G : ML M) :=
  First.total fun i => if pick i then A.val i ω G else 0

theorem PotFits.fibre (h : PotFits k P A) (pick : U.ι → Prop) (ω G) :
    Fits k (C86Z.fibre P pick ω G) (realFibre A pick ω G) := by
  refine Fits.total fun i => ?_
  by_cases hi : pick i
  · simpa only [if_pos hi] using h i ω G
  · simp only [if_neg hi]
    exact Fits.zero k

theorem fibre_ready [Finite U.ι] (P : PotJ α U) (pick : U.ι → Prop) (ω G) :
    FibreReady P pick ω G := by
  letI := Fintype.ofFinite U.ι
  intro u
  exact (hasSum_fintype _).summable

variable [Fintype V] [Fintype E] {src dst : E → V} {s t : ℝ}

theorem fibre_neutral [Finite U.ι] (h : A.Good src dst) (pick : U.ι → Prop) (ω G) :
    Neutral src dst (realFibre A pick ω G) := by
  apply neutral_total (First.summableAt_finite _)
  intro i
  split
  · exact h i ω G
  · exact covariant_zero _ _ _

def Ends.H11 (d : Ends α V E) (src dst : E → V) (A : Jet α) : Prop :=
  ∀ g : V → ℝ,
    ∑ x, g x * (d.samples A true x - d.samples A false x) =
      ∑ e, (g (dst e) - g (src e)) * (d.currents A true e - d.currents A false e)

theorem Ends.row {d : Ends α V E} {J : Jet α} {a : First V E}
    (h : ∀ r e, Fits (d.leg s t r e) J a) (hn : Neutral src dst a)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : d.H11 src dst J := by
  have hb (r : Bool) (x : V) : d.samples J r x = a.dir.1 x (if r then t else s) := by
    have hh := congrArg Complex.re (h r (.inl x)).leg
    simpa [leg, Pick.value, samples] using hh
  have hc (r : Bool) (e : E) : d.currents J r e = a.dir.2 e (if r then t else s) := by
    have hh := congrArg Complex.im (h r (.inr e)).leg
    simpa [leg, Pick.value, currents] using hh
  intro g
  simp only [hb, hc, if_true, Bool.false_eq_true, if_false]
  exact sub_eq_zero.mp (neutral_iff.mp hn g s t hs hst ht)

variable {W : InnerJ α M} {H : Law M V E} {R : FamJ α F} {Z : Cube.Marks V E F}
  {c : Cst} {r : ℝ} {n : ℕ}

theorem H8b_fibre (d : Ends α V E)
    (hw : ∀ u a, InputFits (d.leg s t u a) W H)
    (hf : ∀ u a, StartFits (d.leg s t u a) R Z)
    (hm : FiniteMass F) (hi : Through c r H Z src dst n)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (pick : (stage c r F n).1.ι → Prop) (ω : M.Hist) (G : ML M) :
    d.H11 src dst (C86Z.fibre (stageJ W c r R n).pot pick ω G) := by
  letI := (stage_finite hm c r n).2
  apply Ends.row (a := realFibre (Cube.run c r H Z n).old pick ω G) _
    (fibre_neutral (run_good c r H Z src dst hi).1 pick ω G) hs hst ht
  intro u a
  exact (stage_fits (hw u a) (hf u a) c r n).1.fibre pick ω G

end FH.C86F

#print axioms FH.C86F.PotFits.fibre
#print axioms FH.C86F.fibre_ready
#print axioms FH.C86F.fibre_neutral
#print axioms FH.C86F.Ends.row
#print axioms FH.C86F.H8b_fibre
