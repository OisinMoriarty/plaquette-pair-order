/-
The actual zero-field prefix is independent of the axis bit. This
holds at all positive and zero generations, before or after applying
the choice of subgradient, with no restrictions on the source tilt g.
-/
import FH.Axis_Dark
import FH.Axis_Small
open MeasureTheory FH.C FH.AR FH.HI FH.PA FH.R6
open FH.PB hiding stB prefB prefTB mkS mrX valB
open FHG hiding Fld C17
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {D : Local} (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (μ m : ℝ)

variable (d J : ℕ) [NeZero d] [NeZero J] (k : ℕ) (g : ℝ)

private theorem if_same (p : Prop) {A B : Decidable p} (x y : ℝ) :
    @ite ℝ p A x y = @ite ℝ p B x y := by rw [Subsingleton.elim A B]

theorem fibre (h : Ready b cst F q μ m) (ed : Even d) (hd : 4 ≤ d)
    (a a' : Bool) (T : Finset (Pl d × Fin J)) (Pr : HB d J → Prop)
    (M : Finset (MkB d J)) :
    valB D b cst F q μ m d J k a g 0 T Pr M =
      valB D b cst F q μ m d J k a' g 0 T Pr M := by
  unfold valB
  split_ifs with w
  · have hslice := same_slice b q.ε (Pm' D F q μ m) a d J (cq cst F q).κ g
      (cq cst F q) q.R₀ k (fun s => h s d J ed hd inferInstance inferInstance)
      a' (fun S => hul (d:=d) (J:=J) S = T) w.choose M
    refine Eq.trans ?_ (hslice.trans ?_) <;> refine tsum_congr fun i => ?_ <;>
      exact if_same _ _ _
  · rfl

theorem torus (h : Ready b cst F q μ m) (ed : Even d) (hd : 4 ≤ d)
    (y y' : FHG.Fld) (hy : FH.W.cx y = 0) (hy' : FH.W.cx y' = 0) :
    prefTB D b cst F q μ m d J k y g = prefTB D b cst F q μ m d J k y' g := by
  funext X l mk
  unfold prefTB
  rw [hy,hy']
  split_ifs
  · rfl
  · exact fibre b cst F q μ m d J k g h ed hd y.hor y'.hor _ _ _
  · rfl

theorem axis (h : Ready b cst F q μ m) (y y' : FHG.Fld) (hy : FH.W.cx y = 0)
    (hy' : FH.W.cx y' = 0) :
    prefB D b cst F q μ m k y g = prefB D b cst F q μ m k y' g :=
  torus b cst F q μ m (sid (Rj F q k)) (sid (Rj F q k)) k g h
    (sid_ge _).2 (by unfold sid; omega) y y' hy hy'

theorem prefix_zero (hD : D.Good) (b : SBas D) (cst : CstF) (F : Fix3)
    (ht : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ : ℝ, |μ| ≤ 1 →
      ∀ (m : ℝ) (k : ℕ) (g : ℝ) (y y' : FHG.Fld), FH.W.cx y = 0 → FH.W.cx y' = 0 →
        prefB D b cst F q μ m k y g = prefB D b cst F q μ m k y' g := by
  obtain ⟨t,ht⟩ := eventually_ready b cst F hD ht
  exact ⟨t,fun q hq μ hμ m k g => axis b cst F q μ m k g (ht q hq μ hμ m)⟩

theorem model_zero (hD : D.Good) (b : SBas D) (cst : CstF) (F : Fix3)
    (ht : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ : ℝ, |μ| ≤ 1 →
      ∀ (k : ℕ) (g : ℝ) (y y' : FHG.Fld), FH.W.cx y = 0 → FH.W.cx y' = 0 →
        (FH.P.modelP D (prefB D b cst)).pref F q μ k y g =
          (FH.P.modelP D (prefB D b cst)).pref F q μ k y' g := by
  obtain ⟨t,ht⟩ := prefix_zero hD b cst F ht
  exact ⟨t,fun q hq μ hμ => ht q hq μ hμ (FH.P.mP D q.ε μ)⟩
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.prefix_zero
#print axioms FH.RiskH.Axis.model_zero
