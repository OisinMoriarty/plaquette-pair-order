/-
Reduction to a fixed pointwise mesh construction. There is no uniformity requirement on the words, time domains or crossing labels as functions of a record.
-/
import FH.C8_Limits
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
variable {Pal : Palette} {P₀ : Params} {A : PriorPreds} {ok : State → ℝ → Prop} {R : Run A P₀ c}
  {j : ℕ} {hk : 5 ≤ k} {v : V3_D} {M c₁ ε ω a C₅ Cξ : ℝ}


def MeshGoals (A : PriorPreds) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop :=
  ∀ M > 0, ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ (k : ℕ) (hk : 5 ≤ k), ∃ Cξ : ℝ, 0 ≤ Cξ ∧
  ∀ ω > 0, ω ≤ 1 → ∀ ε > 0, ε ≤ 1 → ∀ (R : Run A P₀ c),
  ∀ (v : V3_D), Real.sqrt (V3_D.sq v) ≤ M → ∀ j : ℕ, ∃ Cm Csep m : ℝ, 0 ≤ Cm ∧ ∀ᶠ n in atTop,
    let a := tempo R n
    let d := sideR R j n
    let T := a^2 * d^3
    ∀ (Q V : Box) (lam : Record) (f : Face → ℝ),
      Frame Pal (R.S n).P c Q V k lam f → Q.s = d → (∀ b, |f b - a * b.dot v| ≤ ε * a) →
      Built Pal (R.S n).P c Q V k hk lam a ω v Cm Csep
        ((C₅ + Cξ * (Real.sqrt ω + ε)) * a) T (C₅ * (ω + 1 / 2 ^ k) * T) m

theorem reduce (fit : Pal.Fits P₀.B) (slots : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N)
    (hM : ∀ S D, ok S D → DR.MeasOk S.Φ) (p : MeshGoals A P₀ c Pal) :
    X.Core_shell17 A P₀ c Pal ok := by
  intro M hm
  obtain ⟨C₅,h5,p₀⟩ := p M hm
  refine ⟨C₅,h5,?_⟩
  intro k hk
  obtain ⟨Cξ,hξ,p₁⟩ := p₀ k hk
  refine ⟨Cξ,hξ,?_⟩
  intro ω hω hω1 ε hε hε1 R hR v hv cp _ hp c₁ hc j
  obtain ⟨Cm,Csep,m,hCm,pt⟩ := p₁ ω hω hω1 ε hε hε1 R v hv j
  refine ⟨Cm,Csep,priceCoeff P₀.τ k m,hCm,coeff_pos ..,?_⟩
  filter_upwards [pt, large R j k M Pal hc] with n p' ls
  dsimp only
  intro Q lam f e hq hs he hr hf
  have hS := R.ok n
  have F : Fine (R.S n).P c Q k := ⟨hq,hS.d1,by rw [size,hs];exact ls.fine,hk⟩
  have ha : ∀ b, |f b| * (2 * (R.S n).P.B)^2 ≤ 1 :=
    fun b => (mul_le_mul_of_nonneg_right (slew (tempo_pos R n) hv hε1 hf b) (sq_nonneg _)).trans ls.act
  have ed : Q.s = sideR R j n := hs
  have ex := F.ex hr ha (by rw [ed];exact ls.exc)
  have s32 : 32 * c.k₀ ≤ Q.s := F.wide.trans
    (div_le_self (by linarith [F.one]) (one_le_pow₀ (by norm_num)))
  refine ⟨by rw [← hs];exact vol_lower hq s32 (by linarith [F.k0]),
    (Q.x1,Q.x2),exc (R.S n).P Q lam k,ex,?_⟩
  intro θ hθ W hw hsw hx hy ht
  obtain ⟨V,z,t,pl,g,et⟩ := align hq hk F.k0 F.wide hp hθ.1 hw (hsw.trans hs.symm) hx hy ht
  have vol := g.vbound
  rw [(pl.core hk).vol] at vol
  refine ⟨vol.1,vol.2,?_⟩
  have fr : Frame Pal (R.S n).P c Q V k lam f :=
    F.frame g et hθ.2 (by rw [hS.same.B];exact fit) (by rw [hS.same.B];exact slots)
      hr ha (by rw [ed];exact ls.dg)
  have t' := link_plan hS (hM _ _ (hR n)) he fr pl (p' Q V lam f fr ed hf)
  rw [size,ed] at t'
  exact t'

end FH.C8
#print axioms FH.C8.reduce
