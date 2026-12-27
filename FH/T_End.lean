/-
FH.T_End: how the parts fit, assembled. `HInput`, the hypothesis of the proof of Theorem 0.1 (FH.HR_All) that carries Parts B-H and J, from named
statements of the parts with one list of constants. No axioms, no `sorry`.
-/
import FH.T_J3
import FH.T_Std
open MeasureTheory Filter Topology
noncomputable section
namespace FH.T
open FH FHG FH.HI

/-- Order of constants, as in 0.8: `h, C_per, ε₂^*, c_q, C_q, k_max, C_T1, C_tr` (microscopic, before `F`); items 1–3 `F` with `8C_per ≤ C₁`; `s₀` of D.4;
thresholds; `D_f, Λ, r₀, ε₀, R₀`; `L₁`; `ε`. -/
theorem HInput_all {rk : RankRule} {M : Model} (hM : M.Ok)
    (f19 : ∀ X : Fixd, FixOk X → F_19t rk X) (c11 : FHGR.C11at (pull rk) M) (c11t : C11tail (pull rk) M) (e2 : Eps2N (pull rk) M)
    {gX : ℝ → ℝ} {Cn Kn em : ℝ} (hem : 0 < em) (pn : PureNear M gX Cn Kn em) (hs : SubN M)
    (g9 : FHGR.G_9 (pull rk) M) (g10 : FHGR.G_10L (pull rk) M) {h : HC} (pH : PartHat (pull rk) M h)
    {Cper e2s cq Cq kmax : ℝ} (he2 : 0 < e2s) (g17 : G_17c (pull rk) M h Cper e2s) (g20 : G_20c (pull rk) M h e2s) (hd : DensN (pull rk) M h e2s cq Cq)
    {F : Fix3} (hF : F.Ok) (hτ : F.X.P₀.τ = M.τ) (hC : 8 * Cper ≤ F.X.C₁) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀)
    (f1 : ∀ Cs > 0, ∀ ps > 0, F_1t rk (XF F Cs ps) kmax cq Cq) (f20 : ∀ Cs > 0, ∀ ps > 0, F_20t rk (XF F Cs ps))
    (f22 : ∀ Cs > 0, ∀ ps > 0, F_22t rk (XF F Cs ps) kmax cq Cq) (hDD : DNamed rk M h F hF kmax)
    {D : Local} (hDτ : 0 < D.τ) {CT Ctr c Cβ : ℝ} (hc : 0 < c) (hcC : c < Cβ)
    (h1 : ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L →
      ∀ μ m, |μ| ≤ 1 → FHG.InI M F q L μ → FHG.Sub M ε μ m → FHG.Top10 (pull rk) M F { q with ε := ε } μ m L →
        FHG.PotOkM q.ε₀ (FHG.Pref M F { q with ε := ε } μ L) →
      ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) → ∀ j : Bool, ∀ h, (h = hN L ∨ h = -hN L) → H1at D CT ε μ β h L j)
    (h21 : ∀ μs > 0, ∃ ε3 > 0, ∃ L3, H_21 D Ctr μs ε3 c Cβ L3) : ∃ εH > 0, HInput D CT Ctr c Cβ εH :=
  have st := stdN_of hM hem pn
  HInput_from hM (F19_supplies f19 c11t st) g9 g10 c11 c11t e2 pH he2 g17 g20 hF hτ hC h4 hs hDτ hc hcC h1 h21
    (side_from hM e2 he2 st hd hF hτ h4 f1 f20 f22 hDD)
end FH.T
#print axioms FH.T.HInput_all
