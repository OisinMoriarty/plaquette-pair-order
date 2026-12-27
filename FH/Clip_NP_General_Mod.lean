/-
The analytic model clauses transfer to the history subtype. The locality
integral only needs test observables that agree on pairs in the subtype.
-/
import FH.Clip_NP_General_Keep
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Part
open FH.RiskH.Part
open FH.R5 FH.R6
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

def LocalK (M : PM) (g : ℝ) (S : Set M.Hist)
    (agree : Finset M.Cell → M.Hist → M.Hist → Prop) : Prop :=
  ∀ Q X G (p q : M.Hist × ML M), p.1 ∈ S → q.1 ∈ S → M.cells Q ⊆ X →
    (∀ z ∈ G, 0 < M.depth Q (M.mcell z)) → Same M agree X p q →
    ∀ F : M.Hist → ℂ, Measurable F →
      (∀ ω ω', ω ∈ S → ω' ∈ S → agree X ω ω' → F ω = F ω') →
    ∫ ω, F ω ∂M.ker g Q G (M.ext Q p.1 p.2) =
      ∫ ω, F ω ∂M.ker g Q G (M.ext Q q.1 q.2)

theorem mx (ms : MeasurableSet S) (a : Mx M mG g) : Mx (keep M S) mG g := by
  refine ⟨a.un,a.has,(comap_m ms).comp a.mker,?_,?_⟩
  · have h : Measurable fun z : M.Cb × S × ML M => (z.1,z.2.1.1,z.2.2) :=
      measurable_fst.prodMk ((measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    exact h a.mI
  · intro Q G e
    letI := a.kfin Q G e
    exact finite ms _

theorem crude (ms : MeasurableSet S) {Cn ys : ℝ} (a : Crude6 M Ki ok g Cn ys) :
    Crude6 (keep M S) (moves M S Ki) ok g Cn ys := by
  intro Q e G y h1 h2 h3 h4 h5
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le _)) (a Q e G y h1 h2 h3 h4 h5)
  exact lint_le ms _ (fun ω => er (‖M.wi Q y ω‖ * Real.exp (Ki Q ω)))

theorem ms6 (S : Set M.Hist) (a : Meas6 M Ki g) :
    Meas6 (keep M S) (moves M S Ki) g := by
  have h : Measurable fun z : M.Cb × S => (z.1,z.2.1) :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  exact ⟨fun Q => (a.Kmeas Q).comp measurable_subtype_coe,
    fun y => (a.mwi y).comp h, fun G => (a.mext G).comp h,a.mcells⟩

variable {E : M.Ext → Prop} (h : Cover M g S E)
include h

theorem Cover.lx (a : Lx6 M g agree) (b : LocalK M g S agree) :
    Lx6 (keep M S) g (agrees M S agree) := by
  refine ⟨fun X Y ω ω' => a.amono X Y ω.1 ω'.1,fun X ω => a.arefl X ω.1,
    fun Q X y ω ω' => a.wiloc Q X y ω.1 ω'.1,?_⟩
  intro Q X G p q hX hG hs F mF hF
  let F' : M.Hist → ℂ := Function.extend (Subtype.val : S → M.Hist) F 0
  have mF' : Measurable F' := (MeasurableEmbedding.subtype_coe h.ms).measurable_extend mF measurable_const
  have eF : ∀ ω : S, F' ω.1 = F ω := fun ω => Subtype.val_injective.extend_apply F 0 ω
  have eq (a : S × ML M) :
      ∫ ω, F ω ∂(keep M S).ker g Q G ((keep M S).ext Q a.1 a.2) =
      ∫ ω, F' ω ∂M.ker g Q G (M.ext Q a.1.1 a.2) := by
    rw [← h.ker_int (h.take Q a.1 a.2 a.1.2) Q G F']
    exact integral_congr_ae (ae_of_all _ fun ω => (eF ω).symm)
  refine (eq p).trans (Eq.trans ?_ (eq q).symm)
  refine b Q X G (p.1.1,p.2) (q.1.1,q.2) p.1.2 q.1.2 hX hG hs F' mF' ?_
  intro ω ω' hω hω' e
  exact (eF ⟨ω,hω⟩).trans ((hF ⟨ω,hω⟩ ⟨ω',hω'⟩ e).trans (eF ⟨ω',hω'⟩).symm)

theorem Cover.mod (a : Mod6 M mG Ki ok g agree c C₅ R₀) (b : LocalK M g S agree) :
    Mod6 (keep M S) mG (moves M S Ki) ok g (agrees M S agree) c C₅ R₀ := by
  exact ⟨a.rate,crude h.ms a.crude,
    ⟨a.geo.ball_card,a.geo.bary,a.geo.prob,a.geo.trial,a.geo.nT⟩,
    ⟨a.bgeo.dist0,a.bgeo.symm,a.bgeo.tri,a.bgeo.near,a.bgeo.ball,a.bgeo.mono⟩,
    ⟨a.balg.k0,a.balg.kadd,fun ω => a.balg.w0 ω.1,fun Q ω => a.balg.wi0 Q ω.1,
      fun Q ω => a.balg.wreal Q ω.1, fun Q ω => a.balg.plain Q ω.1⟩,
    a.bconn,⟨fun Q ω => a.den.winz Q ω.1, fun Q ω => a.den.wchg Q ω.1⟩,
    ms6 S a.ms,fun Q X p q => a.loc Q X (p.1.1,p.2) (q.1.1,q.2),
    ⟨a.gx.cell_card,a.gx.col⟩,h.lx a.lx b,mx h.ms a.mx⟩

end FH.RiskH.NP.Part
#print axioms FH.RiskH.NP.Part.Cover.mod
