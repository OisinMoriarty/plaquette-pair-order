/-
Fill the leaves of the graded decomposition. The constant K controls
the pin rate times the length. The small leaves use no phase property.
-/
import FH.F8_Ready
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FHG (Fix3 Model Par Thr prm Pref)
open FHGR.U (Item3)
variable {F : Fix3} {q : Par} {M : Model} {rk : FHG.RankRule}
variable {μ m R K Cb C0 B : ℝ} {j : ℕ} {H Ha : ℝ≥0∞} {b : Fin 3 → ℝ}

def budget (F : Fix3) (C0 K : ℝ) := |F.X.C₂| + 1 + C0*(258+K)
def total (F : Fix3) (C0 K : ℝ) := plainC F.σ (budget F C0 K) (seam F.X.P₀.τ)
theorem budget_pos (c : 0 < C0) (k : 1 ≤ K) (F : Fix3) : 0 < budget F C0 K := by
  unfold budget; positivity
theorem total_nn (c : 0 < C0) (k : 1 ≤ K) (hF : F.Ok) : 0 ≤ total F C0 K := by
  have := F.X.P₀.hτ
  exact plainC_nn hF.x.g11.1 (budget_pos c k F).le (by unfold seam; positivity)

theorem exact_num {P : Params} {u : ℝ} {Q : Box} (hu : 1 ≤ u) (v : Q.vol = u^3)
    (hc : 0 < C0) (hk : 1 ≤ K) (h : F.Ok) (ps : P.σ = F.σ)
    (l : F.X.C₁ ≤ B) (b : Fin 3 → ℝ) :
    1 + (P.p * Q.vol + F.X.C₁ * FHG.n3 b ^ 2 * Q.vol + F.X.C₂ * u ^ (2 + P.σ)) ≤
      dens (main P B b) (budget F C0 K) F.σ u * Q.vol := by
  have p : 0 < u := by linarith
  have s : 0 < F.σ := h.x.g11.1
  have v1 : 1 ≤ u^(2+F.σ) := Real.one_le_rpow hu (by linarith)
  have a : F.X.C₂ + 1 ≤ budget F C0 K := by
    unfold budget
    linarith [le_abs_self F.X.C₂,show 0 ≤ C0*(258+K) by positivity]
  have r : budget F C0 K * (u^F.σ/u) * Q.vol = budget F C0 K * u^(2+F.σ) := by
    rw [v,Real.rpow_add p, Real.rpow_two]; field_simp
  rw [ps]
  unfold dens main
  rw [add_mul,r,add_mul]
  linarith only [v1, mul_le_mul_of_nonneg_right a (show 0 ≤ u^(2+F.σ) by positivity),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (sq_nonneg (FHG.n3 b))) (volume_nn Q)]

variable [Item3]

theorem Ready.bound (r : Ready rk M F q μ m R Cb C0) (hF : F.Ok) {t : Thr} (hq : q.Ok F t)
    (po : FHGR.U.PotOkM q.ε₀ (Pref M F q μ R))
    (c : 0 < C0) (k : 1 ≤ K)
    (hb : Cb ≤ B) (hx : F.X.C₁ ≤ B)
    (small : (mesh j:ℝ) ≤ R/2)
    (price : Price F (mesh j) H Ha) (tilt : FHG.B10 F.X.P₀ (mesh j) H b)
    (g : (mesh j:ℝ) * gOf Ha ≤ K)
    {Q : Box} (lg : Large Q (mesh j)) {lam : Record} (wall : FHG.Unrestr Q lam)
    {e : FHG.ExtM} (ext : FHGR.U.ExtOk e Q lam) :
    FHG.Zo (prm M F q μ m) (gOf Ha) b (Pref M F q μ R) e Q lam ≤
      er (Real.exp (dens (main (prm M F q μ m) B b) (total F C0 K) F.σ (mesh j) * Q.vol)) := by
  obtain ⟨g0,g1⟩ := FHGR.gOf_mem Ha
  have d : Data (prm M F q μ m) (gOf Ha) b (Pref M F q μ R) :=
    ⟨g0,g1,tilt_unit hF (mesh_one _) tilt,po⟩
  have a := budget_pos c k F
  refine dyadic d (show 0 < F.σ from hF.x.g11.1) a.le ?_ lg wall ext
  intro i hi V v eq
  have x := mesh_one i
  have x0 : 0 < (mesh i:ℝ) := by linarith
  have ij : (mesh i:ℝ) ≤ mesh j := by exact_mod_cast mesh_mono hi
  by_cases l : i = 0 ∨ (mesh i:ℝ) < 3/2*q.Df
  · have cost : (mesh i:ℝ)*(q.ε₀+gOf Ha) ≤ 256 + K := by
      rw [mul_add]
      exact add_le_add (eps_leaf hq l) ((mul_le_mul_of_nonneg_right ij g0).trans g)
    unfold SS
    refine iSup_le fun lam => iSup_le fun hl => Bare.scale r.bare d c.le (show 0 ≤ F.σ from hF.x.g11.1.le) a.le ?_ (pay x0 c.le hb cost) x v.lg hl .open_
    unfold budget
    linarith [abs_nonneg F.X.C₂]
  push_neg at l
  obtain ⟨sq,l1,l2,len⟩ := eq.resolve_left l.1
  obtain ⟨hp,hp',ic⟩ := r.prev _ l.2 (ij.trans small)
  have vol : V.vol = (mesh i:ℝ)^3 := by unfold Box.vol;rw [l1,l2,len];ring
  have pr := price.down hF x0 ij
  exact (exact_cube vol sq v.side (x.trans v.lg.2.2) hp pr.high pr.window
    (tilt_down hF x0 ij tilt) po hp' ic).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (exact_num (P := prm M F q μ m) x vol c k hF rfl hx b)))

end FH.F8
#print axioms FH.F8.Ready.bound
