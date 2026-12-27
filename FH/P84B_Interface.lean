/-
Interface of group P84B: Theorem B.13 on the torus d x d x J, for the actual
rank, parameters and prefix, with arbitrary old flags. `need_bare` and
`need_screen` have the types asked for in P84T_NeedScreen. `ScreenOn` is the
statement `Screen` at the fixed torus of the field, where it is proved.
-/
import FH.P84B_Final
import FH.P84T_NeedScreen
import FH.R5_Item3
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84B
attribute [local irreducible] FHG.cps
open FH Classical P84T FH.HX.U FH.HI FH.PA FH.R6 FH.P
open FH.P84R (fresh fresh_law)
open FHG (Fld Fix3 Par Thr Model prm Jd TorOk InI tvol)
open FHGR (Hof)
open FHGR.U (Adm3)
open FHGR.U.W (C10T)

variable {Cf : ℝ → ℝ} {D : Local} {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr}
local notation "M₀" => modelP D (prefB D b cst)

theorem same (M : Model) (F : Fix3) (q : Par) (μ m : ℝ) : FHG.SameP F.X.P₀ (prm M F q μ m) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- the elementary grain, item 3 of 0.8 with the choice of Part D -/
def Grain [FHGR.U.Item3] : Prop := ∀ F : Fix3, Adm3 F → 8192 ≤ (F.X.P₀.B:ℝ)

theorem grain {T : FH.R5.Tl} (ht : T.Ok) : @Grain (FH.R5.item3 T) := by
  intro F hF
  letI := FH.R5.item3 T
  have h : FH.R5.Itm T F := by unfold Adm3 at hF; exact hF
  have q := ht.cP
  norm_num [b₀] at q
  linarith [h.BcP]

/-- the target of the group, given the grain and C.10 -/
theorem need_bare_of [FHGR.U.Item3] (hB : Grain) (hD : D.Good) (hc : CstB6 Cf D cst t1)
    (cy : C10T rank M₀) : NeedBare M₀ := by
  intro F hF hτ Clow
  obtain ⟨t,h⟩ := stage hD hc cy hF hτ Clow
  refine ⟨t,fun Cy hy C => ?_⟩
  obtain ⟨d1,h⟩ := h Cy hy
  obtain ⟨d2,k⟩ := torus hF.ok (hB F hF) C
  refine ⟨max d1 d2,fun q hq μ m d J g y hd ht hi hs hg hY hl G A L x v dom lo hi' => ?_⟩
  have s := h q hq μ m d J g y ((le_max_left _ _).trans hd) ht hi hs hg hY hl
  exact k _ d J g q.Λ y _ (same _ F q μ m) ((le_max_right _ _).trans hd) ht hg s.range
    ((one_le_pow₀ hq.Df.2).trans hq.Λ) G A L (fresh x v) (fresh_law x v) dom lo hi'

/-- Arbitrary old flags. -/
theorem need_screen_of [FHGR.U.Item3] (hB : Grain) (hD : D.Good) (hc : CstB6 Cf D cst t1)
    (cy : C10T rank M₀) : NeedScreen M₀ := need_of_bare (need_bare_of hB hD hc cy)

section Actual
variable {T : FH.R5.Tl}

/-- For the constants of the closing theorem no grain hypothesis is left. -/
theorem need_bare (ht : T.Ok) (hD : D.Good)
    (hc : @CstB6 (FH.R5.item3 T) Cf D cst t1)
    (cy : @C10T (FH.R5.item3 T) rank M₀) : @NeedBare (FH.R5.item3 T) M₀ :=
  @need_bare_of Cf D b cst t1 (FH.R5.item3 T) (grain ht) hD hc cy

theorem need_screen (ht : T.Ok) (hD : D.Good)
    (hc : @CstB6 (FH.R5.item3 T) Cf D cst t1)
    (cy : @C10T (FH.R5.item3 T) rank M₀) : @NeedScreen (FH.R5.item3 T) M₀ :=
  @need_screen_of Cf D b cst t1 (FH.R5.item3 T) (grain ht) hD hc cy
end Actual

/-- `Screen` with the torus of the arena fixed. `Edges` alone does not contain
`TorOk`, (G11) or `Range`, so the unrestricted `Screen` is not proved here. -/
def ScreenOn [FHGR.U.Item3] (M : Model) (X : Fix3) (q : Par) (μ m g : ℝ) (k : ℕ) (y : Fld)
    (ε Cs C4 D R : ℝ) (d J : ℕ) : Prop :=
  ∀ c : Arena, Arena.Edges c M X q μ m g k y ε Cs C4 D R → c.d = d → c.J = J →
    ∀ e v, D ≤ v → v ≤ R → R < c.P.K*v →
      c.total (some (fresh (c.mark e) v)) ≤ (7/8) * FHG.Zper c.P c.g c.y c.Φ c.d c.J

theorem screen_on [FHGR.U.Item3] {M : Model} {X : Fix3} {q : Par} {μ m g : ℝ} {k : ℕ} {y : Fld}
    {ε Cs C4 D : ℝ} {d J : ℕ}
    (r : Range (prm M X q μ m) g y (M.pref X q μ k y g) d J)
    (h : ScreenAt (prm M X q μ m) (Hof g) g y (M.pref X q μ k y g) q.Λ d J
      (baseCost X.X.P₀.τ + 3)) :
    ScreenOn M X q μ m g k y ε Cs C4 D ((d:ℝ)/8) d J := by
  intro c e ed eJ i v _ hv l
  subst ed eJ
  have K0 : (0:ℝ) < c.P.K := by
    have : (256:ℝ) ≤ X.X.P₀.K := by exact_mod_cast e.adm.x.kk.2.1
    rw [e.eP]; exact lt_of_lt_of_le (by norm_num) this
  have r' : Range c.P c.g c.y c.Φ c.d c.J := by rw [e.eP,e.eg,e.ey,e.eΦ]; exact r
  have h' : ScreenAt c.P c.H c.g c.y c.Φ q.Λ c.d c.J (baseCost c.P.τ + 3) := by
    rw [e.eP,e.eH,e.eg,e.ey,e.eΦ]; exact h
  refine (Arena.screened (C₁:=0) h' r' (by rw [e.cost,Arena.owed]; simp) (by linarith)
    (Arena.mark_dom i) ?_ hv).trans (mul_le_mul_right' ?_ _)
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [← ENNReal.toReal_le_toReal (by simp) (by simp [ENNReal.div_eq_top])]
    norm_num

/-- The repaired input of `edges_all` for the actual model, no screen hypothesis left. -/
theorem screen_actual [FHGR.U.Item3] (hB : Grain) (hD : D.Good) (hc : CstB6 Cf D cst t1)
    (cy : C10T rank M₀) {F : Fix3} (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) (Clow : ℝ) :
    ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ) (g : ℝ) (y : Fld),
      d0 ≤ d → TorOk F d J → InI M₀ F q d μ → FHG.Sub M₀ q.ε μ m → FHGR.G11 F d g →
      y.nm ≤ Cy*(d:ℝ)^(-F.γ) → Prior actual M₀ F q μ m g Clow d →
      ∀ ε Cs C4 D₁, ScreenOn M₀ F q μ m g (Jd F q d) y ε Cs C4 D₁ ((d:ℝ)/8) d J := by
  obtain ⟨t,h⟩ := stage hD hc cy hF hτ Clow
  obtain ⟨t',n⟩ := need_screen_of hB hD hc cy F hF hτ Clow
  refine ⟨t.sup t',fun Cy hy => ?_⟩
  obtain ⟨d1,h⟩ := h Cy hy
  obtain ⟨d2,n⟩ := n Cy hy (baseCost F.X.P₀.τ + 3)
  refine ⟨max d1 d2,fun q hq μ m d J g y hd ht hi hs hg hY hl ε Cs C4 D₁ => ?_⟩
  exact screen_on
    (h q hq.left μ m d J g y ((le_max_left _ _).trans hd) ht hi hs hg hY hl).range
    (n q hq.right μ m d J g y ((le_max_right _ _).trans hd) ht hi hs hg hY hl)

end P84B
#check @P84B.torus
#check @P84B.need_bare
#check @P84B.need_screen
#print axioms P84B.torus
#print axioms P84B.need_bare
#print axioms P84B.need_screen
#print axioms P84B.screen_on
#print axioms P84B.screen_actual
