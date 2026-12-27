/-
Theorem B.13 on the torus, at one scale comparable with the period: the volume
constant may be prescribed, and the flag beats the edges, the clocks and the
partition function.
-/
import FH.P84B_Mass
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace P84B
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu P84T
open FH.P84A FH.BP
open FH.P84R (Dom fresh expW fresh_law)
open FHG (tvol Fix3 TorOk)
open FHGR (Hof)

/-- the trial price per unit volume which pays for `C` and all crude bounds -/
def price (F : Fix3) (C : ℝ) : ℝ :=
  (|C|+(baseCost F.X.P₀.τ+BP.speed (boost F.X.P₀.τ)+3)) * F.Cp * (8*F.X.P₀.K)^3

theorem clocks (F : Fix3) : ∀ᶠ v : ℝ in atTop, ∀ (d : ℕ) (T : List ℝ),
    (d:ℝ) ≤ 8*F.X.P₀.K*v → (T.length:ℝ) ≤ 1000*(2.8*v)^7 →
    (2+4*T.length)*gap (2.8*v)*(BP.speed (boost F.X.P₀.τ)*(d:ℝ)^2) ≤ 1 := by
  have t := F.X.P₀.hτ
  have sp : 0 < BP.speed (boost F.X.P₀.τ) := BP.speed_pos (hot F.X.P₀).hτ
  let c := 4002*BP.speed (boost F.X.P₀.τ)*(8*F.X.P₀.K)^2
  have c0 : 0 ≤ c := by dsimp only [c]; positivity
  filter_upwards [eventually_ge_atTop (max 1 c)] with v hv d T hd hT
  obtain ⟨v1,vc⟩ := max_le_iff.mp hv
  set s := 2.8*v
  have s1 : 1 ≤ s := by dsimp only [s]; linarith
  have vs : v ≤ s := by dsimp only [s]; linarith
  have s7 : 1 ≤ s^7 := one_le_pow₀ s1
  have dd : (d:ℝ)^2 ≤ (8*F.X.P₀.K)^2*s^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hd.trans (by gcongr)) 2
  have k : (2+4*(T.length:ℝ)) ≤ 4002*s^7 := by linarith
  have s3 : s ≤ s^3 := le_self_pow₀ s1 (by decide)
  calc (2+4*(T.length:ℝ))*gap s*(BP.speed (boost F.X.P₀.τ)*(d:ℝ)^2)
      ≤ (4002*s^7)*gap s*(BP.speed (boost F.X.P₀.τ)*((8*F.X.P₀.K)^2*s^2)) := by
        have : 0 ≤ gap s := by unfold gap; positivity
        gcongr
    _ = c/s^3 := by unfold gap; dsimp only [c]; field_simp
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)

theorem screens {F : Fix3} (hF : F.Ok) : ∀ᶠ v : ℝ in atTop, ∀ (P : Params) (d : ℕ) (g : ℝ),
    P.ξ₁ = F.X.P₀.ξ₁ → (d:ℝ) ≤ 8*F.X.P₀.K*v → FHGR.G11 F d g → Screened P (Hof g) v := by
  have g11 := hF.x.g11
  have ks : 0 < F.κs := by unfold Fix3.κs Fix3.σ; linarith [g11.1]
  have ex : F.κs < F.X.P₀.ξ₁ := by
    unfold Fix3.κs Fix3.σ; linarith [g11.1,g11.2.2.2.2.2.1]
  have T := (tendsto_rpow_atTop (show 0 < F.X.P₀.ξ₁-F.κs by linarith)).eventually_ge_atTop
    ((8*F.X.P₀.K:ℝ)^F.κs)
  filter_upwards [T,eventually_gt_atTop 0] with v hv v0 P d g e hd hg
  have g0 : 0 < g := (Real.exp_pos _).trans_le hg.1
  unfold Screened Hof
  rw [if_neg g0.ne',e]
  refine ENNReal.ofReal_le_ofReal ?_
  have l : Real.log (1/g) ≤ (d:ℝ)^F.κs := by
    rw [one_div,Real.log_inv]
    have := Real.log_le_log (Real.exp_pos _) hg.1
    rw [Real.log_exp] at this
    linarith
  refine l.trans ((Real.rpow_le_rpow (Nat.cast_nonneg _) hd ks.le).trans ?_)
  rw [Real.mul_rpow (by positivity) v0.le]
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans_eq ?_
  rw [← Real.rpow_add v0]; congr 1; ring

/-- Theorem B.13 on the torus. The flag may carry any law; old flags are
allowed through `P84T.screen_of_bare_at`. -/
theorem torus {F : Fix3} (hF : F.Ok) (big : 8192 ≤ (F.X.P₀.B:ℝ)) (C : ℝ) :
    ∃ d0 : ℕ, ∀ (P : Params) (d J : ℕ) (g Λ : ℝ) (y : FHG.Fld) (Φ : FHG.MPot),
      FHG.SameP F.X.P₀ P → d0 ≤ d → TorOk F d J → FHGR.G11 F d g → Range P g y Φ d J → 1 ≤ Λ →
      ∀ (G : FHG.Graph) (A : Fold d J G) (L : Names G) (e : FHG.Flag), ∑' ph, e.law ph = 1 →
        Dom d J e.x → (d:ℝ)/(8*P.K) ≤ e.r → e.r ≤ (d:ℝ)/8 →
        expW (-((Λ+1)*G.E)) * FHG.ZT P g y Φ d J G (probe A L P (Hof g) e) ≤
          expW (-(C*tvol d J)) := by
  have K0 : (0:ℝ) < F.X.P₀.K := by
    have : (256:ℝ) ≤ F.X.P₀.K := by exact_mod_cast hF.x.kk.2.1
    linarith
  have t := F.X.P₀.hτ
  have sp : 0 < BP.speed (boost F.X.P₀.τ) := BP.speed_pos (hot F.X.P₀).hτ
  have b0 : 0 ≤ baseCost F.X.P₀.τ := by unfold baseCost; positivity
  have cp := hF.cp
  have p0 : 0 < price F C := by
    unfold price
    have := abs_nonneg C
    positivity
  obtain ⟨r0,hr⟩ := eventually_atTop.mp
    (((quiet hF.x big p0).and (clocks F)).and (screens hF))
  refine ⟨⌈8*F.X.P₀.K*r0⌉₊,fun P d J g Λ y Φ same hd ht hg R hΛ G A L e law dom lo hi => ?_⟩
  have eK : (P.K:ℝ) = F.X.P₀.K := by rw [same.2.2.2.2.2.2.2.2.2]
  have eτ : P.τ = F.X.P₀.τ := same.1
  rw [eK,div_le_iff₀ (by positivity)] at lo
  have wide : (d:ℝ) ≤ 8*F.X.P₀.K*e.r := by linarith
  have d1 : 8*F.X.P₀.K*r0 ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have big_r : r0 ≤ e.r := le_of_mul_le_mul_left (d1.trans wide) (by positivity)
  obtain ⟨⟨q,ck⟩,sc⟩ := hr e.r big_r
  have xi : P.ξ₁ = F.X.P₀.ξ₁ := by
    unfold Params.ξ₁; rw [same.2.2.2.2.1,same.2.2.2.2.2.1]
  obtain ⟨N,T,w,light⟩ := q P (Hof g) d J G A L e same rfl law dom (by linarith) ht.2.2.1
    (sc P d g xi wide hg)
  have d0 : (0:ℝ) < d := by exact_mod_cast R.hd
  have r0' : 0 < e.r := by
    by_contra h
    have : 8*F.X.P₀.K*e.r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have m := moment R A w.small (gap_pos (show 0 < 2.8*e.r by linarith))
    (by rw [eτ]; exact ck d T wide w.short) (probe A L P (Hof g) e) (fun _ => probe_le)
    (light · · · · g y Φ)
  rw [eτ] at m
  change _ * _ ≤ E _
  refine (mul_le_mul_left' m _).trans ?_
  change E _ * E _ ≤ _
  rw [← BP.E_add]
  apply BP.E_le
  have vol : tvol d J ≤ F.Cp*(d:ℝ)^3 := by
    unfold tvol
    have := mul_le_mul_of_nonneg_left ht.2.2.2 (sq_nonneg (d:ℝ))
    linarith
  have cube : (d:ℝ)^3 ≤ (8*F.X.P₀.K)^3*(2.8*e.r)^3 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ d0.le (wide.trans ?_) 3
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  set c := baseCost F.X.P₀.τ+BP.speed (boost F.X.P₀.τ)+3
  have c0 : 0 ≤ |C|+c := by have := abs_nonneg C; dsimp only [c]; positivity
  have pay : (|C|+c)*tvol d J ≤ price F C*(2.8*e.r)^3 := by
    calc _ ≤ (|C|+c)*(F.Cp*((8*F.X.P₀.K)^3*(2.8*e.r)^3)) := by gcongr; exact vol.trans (by gcongr)
      _ = _ := by unfold price; ring
  have v0 : 0 ≤ tvol d J := by unfold tvol; positivity
  have a := mul_le_mul_of_nonneg_right (le_abs_self C) v0
  have b : 0 ≤ (Λ-1)*(G.E:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  linarith

#print axioms torus
end P84B
