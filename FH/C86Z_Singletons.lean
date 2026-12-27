/-
H.8(a). C.5 singleton and residual terms. The new trial law appears in
the ordinary auxiliary variables on residuals, and as a new active flag
on failures. No exceptional list may be selected after seeing a history.
-/
import FH.C86Z_Trials

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.W13 FH.C FH.CY

variable {M : PM} {F₀ F : Fam M 0} {T X α : Type} {U : Pot M} {L L' : Label M 0}
  {R : ℝ} {b j : ℕ} [Fintype α] [Fintype T] [Fintype X]
  {D : Profiles F₀ T} {v : T → X → α} {w : T → ℂ}
  {W W' : InnerJ α M} {P P' : PotJ α U} {H H' : FamJ α F}
  {K K' : LabelJ α L} {B B' : LabelJ α L'}

theorem choose_law (p : Prop) [d : Decidable p] (ha : LabelLaw D v w K K')
    (hb : LabelLaw D v w B B') : LabelLaw D v w (chooseJ p K B) (chooseJ p K' B') := by
  cases d with
  | isTrue _ => exact ha
  | isFalse _ => exact hb

theorem failed_law (hk : LabelLaw D v w K K') (hs : L.S ⊆ M.B L.anchor (32 * R)) (b : ℕ) :
    LabelLaw D v w (failedJ R b K) (failedJ R b K') := by
  unfold LabelLaw MarkLaw
  filter_upwards [hk.flags] with θ hθ
  rcases hθ with hz | ⟨m,hm,h⟩
  · left
    intro ω G s
    change K.val ω G θ.1 θ.2 * _ = 0 ∧ K'.val ω G θ.1 θ.2 * _ = 0
    rw [(hz ω G θ.2).1, (hz ω G θ.2).2, zero_mul]
    exact ⟨rfl,rfl⟩
  · exact .inr ⟨m,hm.mono hs,fun ω G s => (h ω G θ.2).mul_fixed
      (Fixed.base v w (M.fail 0 (s ()) ω G : ℂ))⟩

theorem true_law (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hf : FamLaw D v w H H') (hi : StepReady W P H R b j) (hk : LabelLaw D v w K K')
    (hs : L.S ⊆ M.B L.anchor (32 * R)) (ε : ℝ) :
    LabelLaw D v w (trueResJ W P H R b j ε K) (trueResJ W' P' H' R b j ε K') := by
  have each : ∀ᵐ θ ∂L.π₀.prod (M.trLaw L.anchor R (M.nT 0 R)),
      MarkPoint D v w L.S K K' θ.1 := Measure.quasiMeasurePreserving_fst.ae hk
  unfold LabelLaw MarkLaw
  filter_upwards [each] with θ hθ
  rcases hθ with hz | ⟨m,hm,h⟩
  · left
    intro ω G s
    change K.val ω G θ.1 s * _ = 0 ∧ K'.val ω G θ.1 s * _ = 0
    rw [(hz ω G s).1, (hz ω G s).2, zero_mul, zero_mul]
    exact ⟨rfl,rfl⟩
  · right
    refine ⟨m,hm.mono hs,?_⟩
    intro ω G s
    refine (h ω G s).mul_fixed ?_
    exact Ward.sum fun i _ => (fixed_res hd hw hu hf hi (θ.2.2 i) ω G).scale _

theorem dummy_law (hd : Boundary D) (hw : InnerLaw D v w W W') (hu : PotLaw v w P P')
    (hf : FamLaw D v w H H') (hi : StepReady W P H R b j) (a : F.ι) (ha : Elig b (F.lab a))
    (c₀ ε : ℝ) :
    LabelLaw D v w (dumResJ W P H R b j c₀ ε (H.lab a))
      (dumResJ W' P' H' R b j c₀ ε (H'.lab a)) := by
  unfold LabelLaw MarkLaw
  filter_upwards [hi.side.trial a ha, (hi.trial a ha).lists] with q hq hl
  right
  refine ⟨0, Supports.empty _ _, ?_⟩
  intro ω G s
  apply fixed_exclude
  intro he
  apply Ward.neg
  exact Ward.sum fun i _ =>
    (fixed_trial hd hw hu hi.old (hf a) q i ω G (hq i) (hl i ω G he)).mul_fixed
      (fixed_res hd hw hu hf hi (q.2 i) ω G)

#print axioms choose_law
#print axioms failed_law
#print axioms true_law
#print axioms dummy_law
end FH.C86Z
