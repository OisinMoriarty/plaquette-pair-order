/-
FH.R8_GPrep. Lower half of (G28) with the infinite-volume pressure.
The open kernels do not read the pressure parameter, so the limits at any
two choices of this parameter agree. The O(1/D) discrepancy is negligible
for both exponents used in (GP).
-/
import FH.K_Cst
import FH.KQ_J16
import FH.R8_Tor
import FH.X_G
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.T.U
open FHG (Model Fix3 Par Thr InI Sub Pref prm HC)
open FH.T (pull XF caseOf)

lemma sq3_eq (z : V3_D) : FHG.sq3 z = V3_D.sq z := by
  unfold FHG.sq3 FHG.n3 V3_D.sq
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem pres_le {C C' : Case} {p p' str : ℝ}
    (eq : ∀ m : ℕ, openSup (st (setP C p)) str (cubeBox m) 0 =
      openSup (st (setP C' p')) str (cubeBox m) 0)
    (h : PresOk str (st (setP C p))) (h' : PresOk str (st (setP C' p'))) :
    p ≤ p' := by
  by_contra! hlt
  let ε := (p - p') / 3
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨m, hm, a, b⟩ := ((eventually_ge_atTop (1 : ℕ)).and ((h ε hε).and (h' ε hε))).exists
  have x := EReal.coe_le_coe_iff.1 (a.1.trans ((eq m).le.trans b.2))
  change (p - ε) * (cubeBox m).vol ≤ (p' + ε) * (cubeBox m).vol at x
  rw [KQ.cb_vol hm] at x
  have xp : 0 < ((b₀ : ℝ) * m) ^ 3 := by unfold b₀; positivity
  have l := le_of_mul_le_mul_right x xp
  unfold ε at l
  linarith

theorem pres_eq {C : Case} {p p' str : ℝ}
    (h : PresOk str (st (setP C p))) (h' : PresOk str (st (setP C p'))) :
    p = p' := le_antisymm (pres_le (fun _ => rfl) h h') (pres_le (fun _ => rfl) h' h)

lemma absorb_pressure {α ε a₀ Cp : ℝ} (hα : 2 * α < 1) (hε : 0 < ε) (ha : 0 < a₀) :
    ∀ᶠ d : ℝ in atTop, ∀ D ≥ d, Cp / D ≤ ε * (a₀ * d ^ (-α)) ^ 2 := by
  have t := tendsto_rpow_atTop (show 0 < 1 - 2 * α by linarith)
  filter_upwards [t.eventually_ge_atTop (|Cp| / (ε * a₀ ^ 2)), eventually_gt_atTop 0] with d h h0
  intro D hd
  have B := (div_le_iff₀ (show 0 < ε * a₀ ^ 2 by positivity)).1 h
  have r : d ^ (1 - 2 * α) = d * (d ^ (-α)) ^ 2 := by
    rw [show 1 - 2 * α = 1 + (-α + -α) by ring, Real.rpow_add h0, Real.rpow_add h0,
        Real.rpow_one, sq]
  rw [r] at B
  refine le_trans (div_le_div_of_nonneg_right (le_abs_self Cp) (h0.le.trans hd)) ?_
  refine le_trans (div_le_div_of_nonneg_left (abs_nonneg _) h0 hd) ?_
  rw [div_le_iff₀ h0]
  linarith

lemma gp_log {P : Params} {Φ : MPot} {d : ℕ} {a cp ε p : ℝ} {z : V3_D}
    (pd : FHGR.U.PotOkM P.ε₀ Φ) (hd : 0 < d) (ha : 0 < a)
    (hp : p - P.p ≤ ε / 2 * a ^ 2)
    (hg : cp * FHG.sq3 z - ε / 2 ≤ (a ^ 2)⁻¹ *
      (Real.log (FHG.Zper P 0 (FHG.Fld.of (a • z)) Φ d d).toReal / FHG.tvol d d - P.p)) :
    lower (p * (d : ℝ) ^ 3 + (cp * V3_D.sq z - ε) * a ^ 2 * (d : ℝ) ^ 3)
      (FHG.Zper {P with p := p} 0 (FHG.Fld.of (a • z)) Φ d d) := by
  change lower _ (FHG.Zper P 0 (FHG.Fld.of (a • z)) Φ d d)
  unfold lower logZ
  rw [if_neg (FH.P.Zper_pos _ _ _ _ _), if_neg (FH.P.Zper_fin pd.toPotOkM _ _ _ _ _)]
  apply EReal.coe_le_coe_iff.2
  rw [sq3_eq, FHG.tvol, ← pow_succ, le_inv_mul_iff₀ (sq_pos_of_pos ha), le_sub_iff_add_le, le_div_iff₀ (by positivity)] at hg
  linarith only [hg, mul_le_mul_of_nonneg_right hp (show 0 ≤ (d : ℝ) ^ 3 by positivity)]

variable [FHGR.U.Item3] {rk₀ : FH.B.RankRule} {M : Model}
local notation "rkG" => FH.T.pull (FH.W.rkF rk₀)

theorem g14_core (bc : FHGR.U.W.PartBC rk₀ M) (r : FHGR.U.X.RestG9 rkG M)
    (c : FHGR.U.X.CoreX rkG M) : FHGR.U.G_14 rkG M := by
  have g9 := (FHGR.U.X.G_9_of bc r).2
  have cA := (FHGR.U.W.c11_forms bc r.ok r.pbd).2.2.1
  exact FHGR.U.Y.G14_of r.ok c.g5 c.g6 g9 c.g12 (FHGR.U.G13_of g9 c.jen c.trans) r.id19 c.facts cA

end FH.R8
#print axioms FH.R8.g14_core
#print axioms FH.R8.gp_log
