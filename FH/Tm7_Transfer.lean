/-
FH.Tm7_Transfer. The terminal price applies to each admitted wall with the original skew factor, field and slope.
-/
import FH.Tm7_Base
import FH.Tm7_Stages
import FH.Tm7_Cancel
import FH.Tm7_Scale
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Tm7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ}
variable [FHGR.U.Item3] {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}

theorem transfer (h : FHGR.U.X.Dat7 rk M F q s₀ C₁₇ CK Cl Cy μ m d g y j u)
    (hf : FHGR.U.Adm3 F) (hD : 1 ≤ q.Df) (hu : u ≤ 3 * q.Df)
    (h0 : 0 ≤ q.ε₀) (h1 : q.ε₀ ≤ 1) (p : |μ| ≤ 2) (v : |2*m| ≤ 6)
    (hg : g < 1) (hy : y.nm ≤ 1/4)
    (hn : norm q.ε₀ (M.pref F q μ j y g)) (hz : ∀ x l, M.pref F q μ j y g ∅ x l = 0)
    (hc : Q.IsCube) (hs : Q.s = u) (ha : FHG.Adm (FHG.prm M F q μ m) (FHGR.Hof g) Q lam)
    (he : FHGR.U.ExtOk ext Q lam) :
    E (-(price F.X.C4 F.X.P₀.τ (3 + 7*F.σ) * q.Df ^ (3 + 7*F.σ))) * net g Q lam ≤
    FHGR.Zact M F q μ m j y g ext Q lam := by
  have g0 : 0 < g := (Real.exp_pos _).trans_le h.h_g11.1
  have r : 3 ≤ 3 + 7*F.σ := by unfold FHG.Fix3.σ;linarith [hf.ok.x.g11.1]
  have b0 := base h.h_s h0 h1 h.h_inp.2 g0 hg hc hs ha he
  have a := potential hc h0 h1 hz hn ext
  have l := released hc hD (hs.le.trans hu) r F.X.C4 (FHG.prm M F q μ m)
  rw [hs] at l
  exact (mul_le_mul_right' (E_le (neg_le_neg l)) _).trans
    (recover p v ha.1.1 g0.le hg.le hy a b0)

omit [FHGR.U.Item3] in
theorem large (hF : F.Ok) {Cy : ℝ} (hy : 0 < Cy) :
    ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → 1 ≤ (d:ℝ) ∧ 2 * (d:ℝ)^(-F.γ) < 1 ∧ Cy * (d:ℝ)^(-F.γ) ≤ 1/4 := by
  have z := (tendsto_rpow_neg_atTop hF.gpos).comp tendsto_natCast_atTop_atTop
  have u : 0 < min ((1:ℝ)/2) (1/4/Cy) := by positivity
  apply eventually_atTop.1
  filter_upwards [z.eventually (gt_mem_nhds u),eventually_ge_atTop (1:ℕ)] with d k j
  change (d:ℝ)^(-F.γ) < min ((1:ℝ)/2) (1/4/Cy) at k
  obtain ⟨a,b⟩ := lt_min_iff.mp k
  exact ⟨Nat.one_le_cast.mpr j,by linarith,by linarith [(lt_div_iff₀ hy).mp b]⟩

#print axioms transfer
#print axioms large
end FH.Tm7
