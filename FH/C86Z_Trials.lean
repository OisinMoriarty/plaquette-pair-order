/-
H.8(a). Exclusion, almost-everywhere depth, integrated trial lists and the
residual exponential. The bounds or integrability of the probed model
are not inferred from the unprobed C estimates.
-/
import FH.C86Z_Cube

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.W13 FH.C FH.CY

variable {M : PM} {F₀ F : Fam M 0} {T X α : Type}
  {U : Pot M} {L : Label M 0} {R : ℝ} {b j n : ℕ} [Fintype α]

/-- Require the input for the dummy residual before varying the history
and marks. A common full-measure set of lists is used for this step. -/
def ListReady (W : InnerJ α M) (P : PotJ α U) (K : LabelJ α L)
    (R : ℝ) (q : Tr M n) : Prop :=
  ∀ i ω G, ¬ M.has (M.B L.anchor (4 * R)) G →
    M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) → CubeReady W P K q i (M.ext (q.2 i) ω G)

structure TrialReady (W : InnerJ α M) (P : PotJ α U) (K : LabelJ α L) (R : ℝ) : Prop where
  lists : ∀ᵐ q ∂M.trLaw L.anchor R (M.nT 0 R), ListReady W P K R q
  int : ∀ ω G, ¬ M.has (M.B L.anchor (4 * R)) G →
    IntJ (M.trLaw L.anchor R (M.nT 0 R)) (triesJ W P K ω G)

/-- The side data are the existing C.12 trial geometry. The other three
hypotheses concern convergence and well-defined ratios at this stage. -/
structure StepReady (W : InnerJ α M) (P : PotJ α U) (H : FamJ α F)
    (R : ℝ) (b j : ℕ) : Prop where
  side : DrSide F R b
  old : P.Ready
  trial : ∀ a, Elig b (F.lab a) → TrialReady W P (H.lab a) R
  added : (newPotJ W P H R b j).Ready

variable [Fintype T] [Fintype X]

def FamLaw (D : Profiles F₀ T) (v : T → X → α) (w : T → ℂ) (H H' : FamJ α F) : Prop :=
  ∀ a, LabelLaw D v w (H.lab a) (H'.lab a)

def StateLaw (D : Profiles F₀ T) (v : T → X → α) (w : T → ℂ)
    {s : Pot M × Fam M 0} (A A' : StateJ α s) : Prop :=
  PotLaw v w A.pot A'.pot ∧ FamLaw D v w A.fam A'.fam

variable {D : Profiles F₀ T} {v : T → X → α} {w : T → ℂ}
  {W W' : InnerJ α M} {P P' : PotJ α U} {K K' : LabelJ α L} {H H' : FamJ α F}

theorem fixed_exclude {G : ML M} {A A' : Jet α}
    (h : ¬ M.has (M.B L.anchor (4 * R)) G → Fixed v w A A') :
    Fixed v w (excludeJ L R G A) (excludeJ L R G A') := by
  unfold excludeJ
  split
  · exact Ward.zero v w 0
  · exact h ‹_›

theorem fixed_correction (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hs : P.Ready) (hk : LabelLaw D v w K K') (ht : DrTrial R L) (hi : TrialReady W P K R)
    (ω G) : Fixed v w (correctionJ W P K R ω G) (correctionJ W' P' K' R ω G) := by
  apply fixed_exclude
  intro he
  apply Ward.integral (hi.int ω G he)
  filter_upwards [ht, hi.lists] with q hq hlist
  exact Ward.sum fun i _ => fixed_trial hd hw hu hs hk q i ω G (hq i) (hlist i ω G he)

theorem fixed_newPot (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hf : FamLaw D v w H H') (hi : StepReady W P H R b j) :
    PotLaw v w (newPotJ W P H R b j) (newPotJ W' P' H' R b j) :=
  fun a ω G => fixed_correction hd hw hu hi.old (hf a.1)
    (hi.side.trial a.1 a.2) (hi.trial a.1 a.2) ω G

theorem fixed_res (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hf : FamLaw D v w H H') (hi : StepReady W P H R b j) (Q ω G) :
    Fixed v w (resJ W P H R b j Q ω G) (resJ W' P' H' R b j Q ω G) :=
  ((fixed_newPot hd hw hu hf hi).on hi.added Q ω G).residual

#print axioms fixed_exclude
#print axioms fixed_correction
#print axioms fixed_newPot
#print axioms fixed_res
end FH.C86Z
