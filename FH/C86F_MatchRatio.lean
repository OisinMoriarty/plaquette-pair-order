/-
Compatibility of labelled jets and real first responses for the actual
guarded C.8 and C.9 operations. The interior match is needed only on the
admitted records, almost everywhere for each individual kernel.
-/
import FH.C86F_Fits
import FH.C86Z_Stages
import FH.C86P_Stages

open FH.W13 FH.C86P FH.C86P.Cube FH.C86Z FH.C MeasureTheory Filter
noncomputable section
namespace FH.C86F

variable {α V E : Type} [Fintype α] {M : PM} {U : Pot M} {L : Label M 0}
  {F : C.Fam M 0} {n : ℕ} {k : Pick α V E}
  {W : InnerJ α M} {H : Law M V E} {P : PotJ α U} {A : Old V E U}
  {K : LabelJ α L} {B : Coef V E L} {R : FamJ α F} {S : Layers V E U F}

def InputFits (k : Pick α V E) (W : InnerJ α M) (H : Law M V E) : Prop :=
  ∀ Q e, M.adm 0 Q e → ∀ G, ∀ᵐ ω ∂M.ker 0 Q G e,
    Fits k (W.wi Q ω) (First.weight 1 (H.proxy Q e ω G))

def PotFits (k : Pick α V E) (P : PotJ α U) (A : Old V E U) : Prop :=
  ∀ i ω G, Fits k (P.val i ω G) (A.val i ω G)

def LabelFits (k : Pick α V E) (K : LabelJ α L) (B : Coef V E L) : Prop :=
  ∀ ω G θ s, Fits k (K.val ω G θ s) (B.val ω G θ s)

def FamFits (k : Pick α V E) (R : FamJ α F) (B : Labels V E F) : Prop :=
  ∀ i, LabelFits k (R.lab i) (B i)

theorem PotFits.on (h : PotFits k P A) (X ω G) :
    Fits k (P.on X ω G) (A.on X ω G) := by
  refine Fits.total (fun i => ?_)
  unfold PotJ.read Old.terms
  split
  · exact Fits.zero k
  · exact h i ω G

theorem PotFits.tot (h : PotFits k P A) (ω G) :
    Fits k (sumJ (fun i => P.val i ω G)) (First.total (fun i => A.val i ω G)) :=
  Fits.total (fun i => h i ω G)

theorem inside_fits (hw : InputFits k W H) (hp : PotFits k P A) {Q e}
    (ha : M.adm 0 Q e) (G) :
    ∀ᵐ ω ∂M.ker 0 Q G e, Fits k (insideJ W P Q G ω) (Cube.ordinary H A Q e ω G) :=
  (hw Q e ha G).mono (fun ω hw' => hw'.mul (hp.on _ ω G).exp)

theorem denominator_fits (hw : InputFits k W H) (hp : PotFits k P A) {Q e}
    (ha : M.adm 0 Q e) : Fits k (denJ W P Q e) (dInt H A Q e) :=
  Fits.mean (inside_fits hw hp ha ∅)

theorem earlier_real (q : Tr M n) (i : Fin n) (ω G) :
    earlier q i ω G = (prior q i ω G : ℂ) := by
  rw [earlier, prior, Complex.ofReal_prod]

theorem numerator_fits (hw : InputFits k W H) (hp : PotFits k P A) (hk : LabelFits k K B)
    (q : Tr M n) (i : Fin n) {e} (ha : M.adm 0 (q.2 i) e) :
    Fits k (numJ W P K q i e) (nInt H A B q i e) := by
  refine Fits.mean (Eventually.of_forall fun θ => Fits.mean ?_)
  filter_upwards [inside_fits hw hp ha (L.marks θ.1)] with ω hω
  unfold markedJ integrand
  rw [earlier_real]
  exact (hω.mul (hk ω _ θ.1 θ.2)).mul (Fits.fixed k _)

theorem trial_fits (hw : InputFits k W H) (hp : PotFits k P A) (hk : LabelFits k K B)
    (q : Tr M n) (i : Fin n) (ω G) :
    Fits k (trialJ W P K q i ω G) (trial H A B q i ω G) :=
  Fits.guarded _ (fun ha => numerator_fits hw hp hk q i ha)
    (fun ha => denominator_fits hw hp ha)

theorem exclude_fits (L : Label M 0) (r : ℝ) (G) {J : Jet α} {a : First V E}
    (h : Fits k J a) : Fits k (excludeJ L r G J) (exclude L r G a) := by
  unfold excludeJ exclude
  split
  · exact Fits.zero k
  · exact h

theorem gain_fits (hw : InputFits k W H) (hp : PotFits k P A) (hk : LabelFits k K B)
    (r : ℝ) (ω G) :
    Fits k (correctionJ W P K r ω G) (gain H A B r ω G) :=
  exclude_fits L r G (Fits.mean (Eventually.of_forall fun q =>
    Fits.sum (fun i _ => trial_fits hw hp hk q i ω G)))

theorem extra_fits (hw : InputFits k W H) (hp : PotFits k P S.old)
    (hf : FamFits k R S.lab) (r b j) :
    PotFits k (newPotJ W P R r b j) (S.extra H r b j) :=
  fun i ω G => gain_fits hw hp (hf i.1) r ω G

theorem residual_fits (hw : InputFits k W H) (hp : PotFits k P S.old)
    (hf : FamFits k R S.lab) (r b j Q ω G) :
    Fits k (resJ W P R r b j Q ω G) (S.residual H r b j Q ω G) :=
  (Fits.one k).sub (((extra_fits hw hp hf r b j).on (M.cells Q) ω G).neg.exp)

end FH.C86F

#print axioms FH.C86F.PotFits.on
#print axioms FH.C86F.PotFits.tot
#print axioms FH.C86F.inside_fits
#print axioms FH.C86F.denominator_fits
#print axioms FH.C86F.earlier_real
#print axioms FH.C86F.numerator_fits
#print axioms FH.C86F.trial_fits
#print axioms FH.C86F.exclude_fits
#print axioms FH.C86F.gain_fits
#print axioms FH.C86F.extra_fits
#print axioms FH.C86F.residual_fits
