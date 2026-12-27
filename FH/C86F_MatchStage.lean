/-
Carry the comparison through all five kinds of labels and every finite
prefix of the actual C.stage. The matching assumption is on the initial
inputs, never on the final output.
-/
import FH.C86F_MatchRatio

open FH.W13 FH.C86P FH.C86P.Cube FH.C86Z FH.C
noncomputable section
namespace FH.C86F
variable {α V E : Type} [Fintype α] {M : PM} {U : Pot M} {L : Label M 0}
  {F : C.Fam M 0} {k : Pick α V E}
  {W : InnerJ α M} {H : Law M V E} {P : PotJ α U}
  {K : LabelJ α L} {B : Coef V E L} {R : FamJ α F} {S : Layers V E U F}

theorem particle_fits (hw : InputFits k W H) (hp : PotFits k P S.old)
    (hf : FamFits k R S.lab) (r b c₀) (p : Particle F b) :
    LabelFits k (particleJ W P R r b c₀ p) (S.part H r b c₀ p) := by
  cases p with
  | inl i => exact hf i
  | inr i =>
    intro ω G θ s
    exact (gain_fits hw hp (hf i.1) r ω G).neg

theorem cluster_fits (hw : InputFits k W H) (hp : PotFits k P S.old)
    (hf : FamFits k R S.lab) (r b c₀) (p : CIx F r b) :
    LabelFits k (clusterJ W P R r b c₀ p) (S.group H r b c₀ p) := by
  intro ω G θ s
  simp only [clusterJ, Layers.group]
  have h := Fits.fixed k (p.1.1.factorial : ℝ)⁻¹
  rw [Complex.ofReal_inv, Complex.ofReal_natCast] at h
  exact h.mul (Fits.prod (fun i _ => particle_fits hw hp hf r b c₀ (p.1.2 i)
    ω G (θ i) (fun j => s ⟨i,j⟩)))

theorem failed_fits (hk : LabelFits k K B) (r b) :
    LabelFits k (failedJ r b K) (Layers.fail r b B) := by
  intro ω G θ s
  exact (hk ω G θ.1 θ.2).mul (Fits.fixed k (M.fail 0 (s ()) ω G))

theorem true_fits (hw : InputFits k W H) (hp : PotFits k P S.old)
    (hf : FamFits k R S.lab) (hk : LabelFits k K B) (r b j ε) :
    LabelFits k (trueResJ W P R r b j ε K) (S.realResidual H r b j ε B) := by
  intro ω G θ s
  simp only [trueResJ, Layers.realResidual]
  refine (hk ω G θ.1 s).mul (Fits.sum (fun i _ => ?_))
  have h := Fits.fixed k (M.I 0 (θ.2.2 i) ω G * prior θ.2 i ω G)
  rw [Complex.ofReal_mul, ← earlier_real] at h
  exact h.mul (residual_fits hw hp hf r b j _ ω G)

theorem dummy_fits (hw : InputFits k W H) (hp : PotFits k P S.old)
    (hf : FamFits k R S.lab) (hk : LabelFits k K B) (r b j c₀ ε) :
    LabelFits k (dumResJ W P R r b j c₀ ε K) (S.dummyResidual H r b j c₀ ε B) := by
  intro ω G q s
  simp only [dumResJ, Layers.dummyResidual]
  exact exclude_fits L r G (Fits.sum (fun i _ =>
    (trial_fits hw hp hk q i ω G).mul (residual_fits hw hp hf r b j _ ω G))).neg

theorem family_fits (hw : InputFits k W H) (hp : PotFits k P S.old)
    (hf : FamFits k R S.lab) (r b j c₀ ε) :
    FamFits k (newFamJ W P R r b j c₀ ε) (S.renew H r b j c₀ ε) := by
  rintro (a | a | ⟨m,a⟩)
  · exact cluster_fits hw hp hf r b c₀ a
  · exact hf a.1
  · fin_cases m
    · exact failed_fits (hf a.1) r b
    · exact true_fits hw hp hf (hf a.1) r b j ε
    · exact dummy_fits hw hp hf (hf a.1) r b j c₀ ε

theorem step_fits (hw : InputFits k W H) (hp : PotFits k P S.old)
    (hf : FamFits k R S.lab) (r b j c₀ ε) :
    PotFits k (stepJ W P R r b j c₀ ε).pot (S.step H r b j c₀ ε).old ∧
    FamFits k (stepJ W P R r b j c₀ ε).fam (S.step H r b j c₀ ε).lab := by
  refine ⟨?_, family_fits hw hp hf r b j c₀ ε⟩
  rintro (a | a) ω G
  · exact hp a ω G
  · exact extra_fits hw hp hf r b j a ω G

def StartFits (k : Pick α V E) (R : FamJ α F) (Z : Cube.Marks V E F) : Prop :=
  ∀ a, LabelFits k (R.lab a) (primitive (F.lab a) (Z a))

variable {Z : Cube.Marks V E F}

theorem stage_fits (hw : InputFits k W H) (hf : StartFits k R Z) (c : Cst) (r : ℝ)
    (n : ℕ) :
    PotFits k (stageJ W c r R n).pot (Cube.run c r H Z n).old ∧
    FamFits k (stageJ W c r R n).fam (Cube.run c r H Z n).lab := by
  induction n with
  | zero =>
    refine ⟨?_, hf⟩
    intro a
    exact Empty.elim a
  | succ n ih =>
    rw [stageJ, Cube.run]
    exact step_fits hw ih.1 ih.2 _ _ _ _ _

def potentialJet (P : PotJ α U) (ω : M.Hist) (G : ML M) :=
  sumJ (fun i => P.val i ω G)

theorem correction_fits (hw : InputFits k W H) (hf : StartFits k R Z) (c : Cst)
    (r : ℝ) (n : ℕ) (ω : M.Hist) (G : ML M) :
    singletonCF k.i k.a (potentialJet (stageJ W c r R n).pot ω G) =
      k.value (correction (Cube.run c r H Z n).old ω G) :=
  ((stage_fits hw hf c r n).1.tot ω G).leg

end FH.C86F

#print axioms FH.C86F.particle_fits
#print axioms FH.C86F.cluster_fits
#print axioms FH.C86F.failed_fits
#print axioms FH.C86F.true_fits
#print axioms FH.C86F.dummy_fits
#print axioms FH.C86F.family_fits
#print axioms FH.C86F.step_fits
#print axioms FH.C86F.stage_fits
#print axioms FH.C86F.correction_fits
