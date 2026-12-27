/-
FH.BP_Floor. B.13 denominator. A uniform cubic lower bound at arbitrary tilt on every admitted screened wall with the prescribed graph caps.
-/
import FH.BP_Tilt
import FH.W_WF
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.HX.Sh
variable {X : Fixd} {rk : RankRule}

theorem band (hX : FixOk X) (C : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ (P : Params) (H : ℝ≥0∞), SameP X.P₀ P →
      Screened P H D → C * br12 P H D ≤ 6 * D^3 := by
  filter_upwards [band_err hX C 0 (show (0:ℝ) < 1 by norm_num),eventually_ge_atTop 1]
    with D r hD P H same hs
  have d0 : 0 < D := by linarith
  have h : H.toReal ≤ D ^ P.ξ₁ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans (by rw [ENNReal.toReal_ofReal (by positivity)])
  have θ : 0 < P.θ₁ := by rw [same.2.2.2.2.1];linarith [hX.g11.1,hX.g11.2.2.2.2.1]
  have ed : D ^ (3-2*P.θ₁) ≤ D^3 := by
    rw [show D^3 = D^(3:ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hD (by linarith)
  linarith only [r P H same h,ed,Real.rpow_nonneg d0.le (3-2*P.γ)]

def cubic (τ M : ℝ) : ℝ := 8*(massC τ M + 1056*τ)

theorem cubic_pos {τ : ℝ} (hτ : 0 < τ) (M : ℝ) : 0 < cubic τ M := by
  unfold cubic massC
  positivity

theorem limit_le {P : Params} {Q : Box} {D : ℝ} (M : ℝ) (h : S8.Sized D Q) :
    limit P M Q ≤ cubic P.τ M * D^3 := by
  have t := P.hτ
  have m : 0 ≤ massC P.τ M + 1056*P.τ := by unfold massC; positivity
  unfold limit cubic
  linarith only [mul_le_mul_of_nonneg_left (size_vol h) m]

def Floor (rk : RankRule) (X : Fixd) : Prop :=
  ∃ C > 0, ∃ D₀ : ℝ, ∀ P : Params, SameP X.P₀ P → Window X.Cst P →
    ∀ (Q : Box) (H Ha : ℝ≥0∞) (b : Fin 3 → ℝ) (Φ : MPot) (lam : Record) (e : ExtM) (G : Graph),
    U.PotOkM P.ε₀ Φ → Q.IsCube → D₀ ≤ Q.s → H ≠ 0 → Screened P H Q.s → Ha ≤ H → n3 b ≤ 1 →
    Admitted P H Q lam → lam.caps.Perm (capsOf rk Q G) → U.ExtOk e Q lam → FH.GraphOk Q G → CapBase G →
    E (-(C * Q.s^3)) ≤ Zo P (gOf Ha) b Φ e Q lam

theorem floor_of (hX : FixOk X) (big : 8192 ≤ (X.P₀.B:ℝ)) (hr : RankOk rk)
    (h12 : FH.U.X.Need_B_12 X) : Floor rk X := by
  obtain ⟨c,_,s₀,r⟩ := h12
  obtain ⟨d,hd⟩ := eventually_atTop.1 (band hX c)
  have c0 := cubic_pos X.P₀.hτ X.Cst
  refine ⟨60 + cubic X.P₀.τ X.Cst, by linarith, max (4*W8.tol X.P₀.B) (max s₀ d), ?_⟩
  intro P same win Q H Ha b Φ lam e G hp hc hs nh sc price hb adm perm he g base
  simp only [max_le_iff] at hs
  have bs := same.2.2.2.2.2.2.2.2.1
  obtain ⟨ins,_⟩ := S8.inset (P:=P) hc (by rw [bs]; exact big) (by rw [bs]; exact hs.1)
  have near := W.capsNear_of hr g base adm.2.2.1.2.1 perm
  obtain ⟨wf,empty,h1,h2,h3,h4,_⟩ := adm
  have low := vacuum_lower (P:=P) win.nn win.le hp ins.szw (gOf Ha)
  have zero := r P Φ Q H Ha lam e vacuum vacuum same win.nn win.le win.slope hp hc hs.2.1 nh sc price
    ⟨wf,empty,near⟩ ⟨h1,h2,h3,h4⟩ he (evenVac _ _) (evenVac _ _) _ low
  obtain ⟨a,f⟩ := gOf_nn Ha
  have tilted := tilt_lower win a f hb hp ins.szq.lo zero
  refine (E_le ?_).trans (of_lower tilted)
  have t := limit_le (P:=P) X.Cst ins.szq
  rw [same.1] at t
  linarith only [t,hd _ hs.2.2 P Ha same (price.trans sc)]

#print axioms floor_of
end FH.BP
