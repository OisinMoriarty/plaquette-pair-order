/-
INPUT INPUT of group `top`: Theorem B.13 on the torus d x d x J (v27 l. 880-918,
used at l. 2831 and 2836), for one fresh flag at scale v in [d/(8K), d/8] and
ARBITRARY old flags. Definitions, and the consequences used by both steps.

`NeedScreen` is the statement with old flags, `NeedBare` the one without.
They are equivalent for our use: old tests are at most one, and their premium
`sum r^(3/2)` is at most a constant times the volume, which is absorbed because
the constant `C` below is arbitrary. So it is enough to prove `NeedBare`.
-/
import FH.P84T_EdgeAll
import FH.P84T_Stage
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.P84R (expW fresh)
open FHG (Fld Fix3 Par Thr Model prm Jd TorOk InI tvol)
open FHGR (Hof)
open FHGR.U (Adm3)

/-- INPUT. The screened bound at fixed parameters, with old flags `Fl` of any
kind. `A`, `L` are the lift and the numbering which the cuts leave behind;
for the initial graph they are `initial` and those of `start_names`. -/
def ScreenAt (P : Params) (H : ℝ≥0∞) (g : ℝ) (y : Fld) (Φ : FHG.MPot) (Λ : ℝ) (d J : ℕ) (C : ℝ) : Prop :=
  ∀ (G : FHG.Graph) (A : Fold d J G) (L : Names G) (Fl : List FHG.Flag) (x : V3) (v : ℝ),
    FH.P84R.Dom d J x → (d:ℝ)/(8*P.K) ≤ v → v ≤ (d:ℝ)/8 →
    expW (-((Λ+1)*G.E)) * FHG.ZT P g y Φ d J G
      (fun h => probes A L P H Fl h * probe A L P H (fresh x v) h) ≤ expW (-(C*tvol d J))

/-- INPUT, and sufficient: the same without old flags. -/
def BareAt (P : Params) (H : ℝ≥0∞) (g : ℝ) (y : Fld) (Φ : FHG.MPot) (Λ : ℝ) (d J : ℕ) (C : ℝ) : Prop :=
  ∀ (G : FHG.Graph) (A : Fold d J G) (L : Names G) (x : V3) (v : ℝ),
    FH.P84R.Dom d J x → (d:ℝ)/(8*P.K) ≤ v → v ≤ (d:ℝ)/8 →
    expW (-((Λ+1)*G.E)) * FHG.ZT P g y Φ d J G
      (fun h => probe A L P H (fresh x v) h) ≤ expW (-(C*tvol d J))

/-- The quantifiers of `TopStepS`; `d0` may depend on `C` and `Cy`, the
thresholds `t` only on `F, C_low`. `At` is `ScreenAt` or `BareAt`. -/
def Uniformly [FHGR.U.Item3] (At : Params → ℝ≥0∞ → ℝ → Fld → FHG.MPot → ℝ → ℕ → ℕ → ℝ → Prop)
    (M : Model) : Prop :=
  ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ Clow : ℝ, ∃ t : Thr, ∀ Cy > 0, ∀ C : ℝ, ∃ d0 : ℕ,
  ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ) (g : ℝ) (y : Fld), d0 ≤ d → TorOk F d J → InI M F q d μ →
    FHG.Sub M q.ε μ m → FHGR.G11 F d g → y.nm ≤ Cy*(d:ℝ)^(-F.γ) → Prior actual M F q μ m g Clow d →
    At (prm M F q μ m) (Hof g) g y (M.pref F q μ (Jd F q d) y g) q.Λ d J C

/-- INPUT: Theorem B.13 on the torus with arbitrary old flags. -/
def NeedScreen [FHGR.U.Item3] (M : Model) : Prop := Uniformly ScreenAt M
/-- INPUT and sufficient. TARGET for group P84B: `NeedBare (modelP D (prefB D b cst))`. -/
def NeedBare [FHGR.U.Item3] (M : Model) : Prop := Uniformly BareAt M

theorem zt_mono {P : Params} {g : ℝ} {y : Fld} {Φ : FHG.MPot} {d J : ℕ} {G : FHG.Graph}
    {f f' : FHG.THist → ℝ≥0∞} (h : ∀ a, f a ≤ f' a) :
    FHG.ZT P g y Φ d J G f ≤ FHG.ZT P g y Φ d J G f' := by
  unfold FHG.ZT
  gcongr
  exact h _

theorem screen_of_bare_at {P : Params} {H : ℝ≥0∞} {g Λ C : ℝ} {y : Fld} {Φ : FHG.MPot} {d J : ℕ}
    (h : BareAt P H g y Φ Λ d J C) : ScreenAt P H g y Φ Λ d J C :=
  fun G A L _ x v a b c => (mul_le_mul_left' (zt_mono fun _ =>
    mul_le_of_le_one_left' probes_le) _).trans (h G A L x v a b c)

theorem need_of_bare [FHGR.U.Item3] {M : Model} (h : NeedBare M) : NeedScreen M := by
  intro F hF hτ Clow
  obtain ⟨t,h⟩ := h F hF hτ Clow
  refine ⟨t,fun Cy hy C => ?_⟩
  obtain ⟨d0,h⟩ := h Cy hy C
  exact ⟨d0,fun q hq μ m d J g y h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    screen_of_bare_at (h q hq μ m d J g y h₁ h₂ h₃ h₄ h₅ h₆ h₇)⟩

namespace Arena
variable {c : Arena} {Λ C C₁ : ℝ} {x : V3} {v : ℝ}

/-- The form used by both steps: any cost up to `C₁ V` above the charges. -/
theorem screened (h : ScreenAt c.P c.H c.g c.y c.Φ Λ c.d c.J C)
    (r : Range c.P c.g c.y c.Φ c.d c.J)
    (cost : c.cost ≤ -((Λ+1)*c.G.E) + C₁*tvol c.d c.J)
    (big : C₁ + baseCost c.P.τ + 3 ≤ C)
    (dom : FH.P84R.Dom c.d c.J x) (lo : (c.d:ℝ)/(8*c.P.K) ≤ v) (hi : v ≤ (c.d:ℝ)/8) :
    c.total (some (fresh x v)) ≤ (1/8) * FHG.Zper c.P c.g c.y c.Φ c.d c.J := by
  have V : 1 ≤ tvol c.d c.J := by
    have a : (1:ℝ) ≤ c.d := by exact_mod_cast r.hd
    have b : (1:ℝ) ≤ c.J := by exact_mod_cast r.hj
    unfold tvol
    nlinarith [one_le_pow₀ a (n:=2)]
  have s := h c.G c.A c.L c.Fl x v dom lo hi
  have w : expW c.cost ≤ expW (C₁*tvol c.d c.J) * expW (-((Λ+1)*c.G.E)) := by
    rw [FH.P84R.expW_add]; exact FH.P84R.expW_le (by linarith)
  have k : expW (-3) ≤ 1/8 := by
    rw [show (1/8:ℝ≥0∞) = ENNReal.ofReal (1/8) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_neg,← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have e := Real.add_one_le_exp (1:ℝ)
    rw [show (3:ℝ) = 1+1+1 by norm_num,Real.exp_add,Real.exp_add]
    nlinarith [mul_le_mul e e (by norm_num) (by positivity)]
  refine (mul_le_mul_right' w _).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_left' s _).trans ?_
  rw [FH.P84R.expW_add]
  refine le_trans ?_ (mul_le_mul' k r.lower)
  change _ ≤ expW _ * expW _
  rw [FH.P84R.expW_add]
  refine FH.P84R.expW_le ?_
  nlinarith [mul_le_mul_of_nonneg_right big (zero_le_one.trans V)]

/-- The former open statement `Screen` of the edge step, with `R = d/8`. -/
theorem screen_of_need [FHGR.U.Item3] {M : Model} {X : Fix3} {q : Par} {μ m g : ℝ} {k : ℕ}
    {y : Fld} {ε Cs C4 D R : ℝ}
    (h : ∀ c : Arena, Edges c M X q μ m g k y ε Cs C4 D R →
      R = (c.d:ℝ)/8 ∧ Range c.P c.g c.y c.Φ c.d c.J ∧
      ScreenAt c.P c.H c.g c.y c.Φ q.Λ c.d c.J (baseCost c.P.τ + 3)) :
    Screen M X q μ m g k y ε Cs C4 D R := by
  intro c e i v _ b l
  obtain ⟨rfl,r,s⟩ := h c e
  have K0 : (0:ℝ) < c.P.K := by
    have : (256:ℝ) ≤ X.X.P₀.K := by exact_mod_cast e.adm.x.kk.2.1
    rw [e.eP]; exact lt_of_lt_of_le (by norm_num) this
  refine (screened (C₁:=0) s r (by rw [e.cost,owed]; simp) (by linarith) (mark_dom i) ?_ b).trans
    (mul_le_mul_right' ?_ _)
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [← ENNReal.toReal_le_toReal (by simp) (by simp [ENNReal.div_eq_top])]
    norm_num

end Arena
#print axioms need_of_bare
#print axioms Arena.screened
#print axioms Arena.screen_of_need
end P84T
