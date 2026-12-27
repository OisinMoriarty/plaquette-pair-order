/-
Local zero-rate estimates for the real prefix at L and charge Λ itself.
Transfer F at a side s ≤ L/2 with a 1/100 logarithmic allowance in
each direction and apply D4 at the prefix of L.
-/
import FH.P84R_Prefix
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu FH.RiskC
open FHG (Fix3 Par Thr Model Jd Rj prm Pref InI Sub Fld)
variable [FHGR.U.Item3] {M : Model} {F : Fix3} {q : Par} {t : Thr}
    {μ m u s₀ : ℝ} {b L : ℕ}

def actualCase (M : Model) (F : Fix3) (q : Par) (μ m : ℝ) (b L : ℕ) : Case :=
  {currentCase M F q μ m (Jd F q L) 0 (radius b L F.X.P₀.K) with Λ := q.Λ}

theorem regular (a : 0 ≤ u)
    (w : FHGR.U.AssertFv (pull rank) F.X (prm M F q μ m) q.Λ q.r₀ (Pref M F q μ u) u)
    (y : TailLe (Pref M F q μ L) (Pref M F q μ u) u (1/100)) :
    RiskC.Regular rank (actualCase M F q μ m b L) F.X.d u := by
  intro Q lam E G Fl e h hs ad p j g f l z
  let c := actualCase M F q μ m b L
  have i : ∀ i, q.Λ-u^(-c.P.δ) ≤ (G.edge i).charge :=
    fun i => (sub_le_self _ (Real.rpow_nonneg a _)).trans (f i)
  have k := FH.T.U.F_tail y (FH.T.U.assertF_iff.1 w)
    Q c.H c.Hact 0 lam E G Fl e h hs top_price (pin_same _ u a _) (tilt_free _ u a _)
      ad p j g g.base i l z.law z.deep z.low z.short z.long
  refine k.trans (mul_le_mul' (expE_le ?_) le_rfl)
  change -(u^(-c.P.δ)*TT c.P c.H u)+2*(1/100) ≤ RiskC.loss c u
  have n : 0 ≤ u^(-c.P.δ)*TT c.P c.H u := by unfold TT;positivity
  unfold RiskC.loss FH.U.τc
  linarith

omit [FHGR.U.Item3] in
theorem Room.bounds (a : Room F q b L) (ok : F.Ok) :
    (F.X.P₀.K:ℝ) * Real.sqrt L ≤ radius b L F.X.P₀.K ∧
    Real.sqrt L ≤ radius b L F.X.P₀.K ∧
    radius b L F.X.P₀.K ≤ (L:ℝ)/2 := by
  let k : ℝ := F.X.P₀.K
  have high : 256 ≤ k := by unfold k;exact_mod_cast ok.x.kk.2.1
  have u : k * Real.sqrt L ≤ radius b L F.X.P₀.K :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith : k ≤ k^2)
      (Real.sqrt_nonneg _)) a.deep
  refine ⟨u,(le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith : 1 ≤ k)).trans u,?_⟩
  exact (div_le_self (by unfold side;positivity : 0 ≤ side b L)
    (by linarith : 1 ≤ 2*k)).trans a.high

theorem fund (p : M.Ok) (h : F.Ok) (k : q.Ok F t)
    (s : SetUp M F q s₀ F.X.C4) (a : Room F q b L)
    (x : InI M F q L μ) (inp : FHGR.U.Inp (pull rank) M F q s₀ μ m (L/2))
    (w : FHGR.U.PotOkM q.ε₀ (Pref M F q μ L))
    (tail : ∀ u, 3/2*q.Df ≤ u → u ≤ L →
      TailLe (Pref M F q μ L) (Pref M F q μ u) u (1/100)) :
    RiskC.Fund rank F (2*M.cμ) F.X.C4 (actualCase M F q μ m b L) := by
  have one : 1 ≤ (L:ℝ) := by exact_mod_cast (by have := a.L2; omega : 1 ≤ L)
  have r : 1 ≤ radius b L F.X.P₀.K :=
    (by norm_num : (1:ℝ) ≤ 1024).trans
      ((max_le_iff.mp (max_le_iff.mp a.room).2).2.trans (a.bounds h).2.1)
  have l : 1 ≤ q.Λ := (one_le_pow₀ k.Df.2).trans k.Λ
  have y : Real.exp (2*(q.Λ-1)^2) ≤ q.r₀ :=
    (Real.exp_le_exp.mpr (by nlinarith : 2*(q.Λ-1)^2 ≤ 2*q.Λ^2)).trans k.r
  refine ⟨h,RiskC.canonical,charge_same,weak_of (FH.T.U.potOk_iff.1 w),
    slope p h k one x,k.Df.2,k.Λ,y,pin_same _ _ (zero_le_one.trans r) _,s.base,
    fun v i => budget_same charge_same (s.enough v i),r,?_,?_,?_⟩
  · have h256 : 256 ≤ (F.X.P₀.K:ℝ) := by exact_mod_cast h.x.kk.2.1
    refine (le_div_iff₀ (by linarith : (0:ℝ) < F.X.P₀.K)).mpr ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (max_le_iff.mp a.room).1
      (Nat.cast_nonneg _)).trans (a.bounds h).1
  · intro u lo hi
    change 3/2*q.Df ≤ u at lo
    have r := hi.trans (a.bounds h).2.2
    exact regular (by linarith [k.Df.2]) (inp.1 u lo r).asF (tail u lo (by linarith))
  exact zero_terminal (zero_le_one.trans r) k.Df.2 s.interval w inp.2

#print axioms regular
#print axioms Room.bounds
#print axioms fund
end FH.P84R
