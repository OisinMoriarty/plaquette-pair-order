/-
FH.N8_Mesh. The common-potential prior estimates control each cube
above the starting scale. Down to the bottom mesh use the bare bound.
-/
import FH.N8_Leaves
import FH.F8_Last
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.N8
open FH FH.HX.Cu FH.F8 FH.T
local notation "er" => ENNReal.ofReal
variable [FHGR.U.Item3] {rk : RankRule} {c : Case} {F : FHG.Fix3}
  {Cs ps Cb C0 K B : ℝ} {H Ha : ℝ≥0∞} {b : Fin 3 → ℝ} {j : ℕ}

omit [FHGR.U.Item3] in
lemma small_eps {X : Fixd} (r : FH.U.SPrior rk X c)
    (a : j = 0 ∨ (mesh j:ℝ) < 3/2*c.Df) :
    (mesh j:ℝ) * c.P.ε₀ ≤ 256 := by
  rcases a with rfl | h
  · have ep : c.P.ε₀ ≤ 1 := by nlinarith [r.par.1,r.par.2.2.2.1,r.par.2.2.2.2.2]
    norm_num [mesh, b₀]
    linarith
  · linarith only [mul_le_mul_of_nonneg_right h.le r.par.2.2.2.1, r.par.2.2.2.2.2]

set_option maxHeartbeats 900000 in
theorem mesh_bound (hF : F.Ok) (pri : FH.U.SPrior rk (XF F Cs ps) c)
    (bare : Bare c.P Cb C0) (hc : 0 < C0) (hk : 1 ≤ K)
    (hb : Cb ≤ B) (hx : F.X.C₁ ≤ B)
    (small : (mesh j:ℝ) ≤ c.D/2)
    (price : FH.F8.Price F (mesh j) H Ha) (tilt : FHG.B10 F.X.P₀ (mesh j) H b)
    (g : (mesh j:ℝ) * gOf Ha ≤ K)
    {Q : Box} (lg : Large Q (mesh j)) {lam : Record} (wall : FHG.Unrestr Q lam)
    {e : FHG.ExtM} (ext : FHGR.U.ExtOk e Q lam) :
    FHG.Zo c.P (gOf Ha) b c.Φ e Q lam ≤
      er (Real.exp (dens (main c.P B b) (total F C0 K) F.σ (mesh j) * Q.vol)) := by
  obtain ⟨g0,g1⟩ := FHGR.gOf_mem Ha
  have data : Data c.P (gOf Ha) b c.Φ :=
    ⟨g0,g1,tilt_unit hF (mesh_one _) tilt,FH.T.U.potOk_iff.mpr pri.c11⟩
  have a := budget_pos hc hk F
  unfold total
  rw [← (show c.P.τ = F.X.P₀.τ from pri.same.1)]
  refine dyadic data (show 0 < F.σ from hF.x.g11.1) a.le ?_ lg wall ext
  intro i hi V v eq
  have x := mesh_one i
  have x0 : 0 < (mesh i:ℝ) := by linarith
  have ij : (mesh i:ℝ) ≤ mesh j := by exact_mod_cast mesh_mono hi
  by_cases l : i = 0 ∨ (mesh i:ℝ) < 3/2*c.Df
  · have cost : (mesh i:ℝ)*(c.P.ε₀+gOf Ha) ≤ 256 + K := by
      rw [mul_add]
      exact add_le_add (small_eps pri l) ((mul_le_mul_of_nonneg_right ij g0).trans g)
    unfold SS
    refine iSup_le fun lam => iSup_le fun hl => Bare.scale bare data hc.le
      (show 0 ≤ F.σ from hF.x.g11.1.le) a.le ?_ (pay x0 hc.le hb cost) x v.lg hl .open_
    unfold FH.F8.budget
    linarith [abs_nonneg F.X.C₂]
  push_neg at l
  obtain ⟨sq,l1,l2,len⟩ := eq.resolve_left l.1
  have vol : V.vol = (mesh i:ℝ)^3 := by unfold Box.vol;rw [l1,l2,len];ring
  have pr := price.down hF x0 ij
  have big : (mesh i:ℝ) ≤ (1-F.X.cgap)*c.D := by
    have hD : 0 < c.D := by linarith
    nlinarith [hF.x.gap.2.trans (min_le_right _ _)]
  exact (leaf_prior (F:=F) (Cs:=Cs) (ps:=ps) pri l.2 big pr (tilt_down hF x0 ij tilt) sq v.side).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (exact_num (F := F) (P := c.P) x vol hc hk hF pri.same.2.2.1 hx b)))

#print axioms mesh_bound
end FH.N8
