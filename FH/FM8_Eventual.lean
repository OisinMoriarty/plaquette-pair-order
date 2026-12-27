/-
FH.FM8_Eventual. The normalized joint moment is at most exponential in volume along every witness sequence.
-/
import FH.FM8_Normalize
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.FM8
open FH FH.U FH.BP
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {X : Fixd} {w : Wit} {c : Case} {Cb M C : ℝ}

variable {Df0 Cb CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
  {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

theorem field_small (hX : FixOk X) (s : U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg) :
    ∀ᶠ n in atTop, n3 (ws n).b ≤ 1 := by
  filter_upwards [s.sq.old.top.eventually_gt_atTop 0, (U.hyp_a s.sq.old hX).eventually
    (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / (|Cb| + 1) by positivity))] with n h0 a
  have p : 0 ≤ (cs n).a := (amp_pos _ _ h0).le
  replace a : dist (cs n).a 0 < 1 / (|Cb| + 1) := a
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg p,lt_div_iff₀ (by positivity)] at a
  exact (s.ok n).fld.trans (by nlinarith [le_abs_self Cb])

theorem control_ev (hX : FixOk X) (hd : 26 ≤ Df0) (hq : 0 < q)
    (s : U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg) :
    ∀ᶠ n in atTop, Controlled rk (cs n) (ws n) (cubic X CA) := by
  filter_upwards [field_small hX s,U.sizes hX s.sq.old,
    s.sq.old.top.eventually_ge_atTop (1202*speed X.P₀.τ)] with n hb ⟨d,t,k,_,p⟩ speed0
  have d0 : 0 < (cs n).D := by linarith
  have a := s.ok n
  have r := s.sq.old.pri n
  have l := (s.sq.pri n).df
  have hΛ : 26 ≤ (cs n).Λ :=
    ((hd.trans l).trans (le_self_pow₀ r.par.1 (by norm_num : (4:ℕ) ≠ 0))).trans r.par.2.1
  have r1 : 1 ≤ (cs n).r₀ :=
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 2*(cs n).Λ^2)).trans r.par.2.2.1
  have b : (ws n).B ≤ |CA| * (cs n).D^3 := by
    have m := s.small n
    unfold Wit.A at m
    have p1 : 0 ≤ n3 (ws n).b ^ 2 * (cs n).D ^ 3 := by positivity
    have p2 : 0 ≤ (cs n).D ^ (2 + (cs n).P.σ) := by positivity
    refine le_trans (b:=CA*(cs n).T) ?_ (mul_le_mul (le_abs_self _) k t.le (abs_nonneg _))
    linarith only [m,le_max_left (ws n).B 0,p1,p2,U.gg_nn s hq d0]
  refine controlled a (s.sq.old.rate n) (c_floor a d p b) ?_
  have z := mass_bound a (window_of r) hb r.c11
    (by rw [a.cube.2];exact d) (by rw [a.cube.2,r.same.1];exact speed0) hΛ
    (delta hX r.same (by rw [a.cube.2];linarith)) r1
  rwa [a.cube.2,r.same.1] at z
#print axioms control_ev
end FH.FM8
