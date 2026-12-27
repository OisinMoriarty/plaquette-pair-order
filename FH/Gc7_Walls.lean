/-
FH.Gc7_Walls. Both reference temperatures lie inside the price window B.9.
-/
import FH.Gc7_Clock
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
variable {e : FHG.Flag} {U : FHG.MPot}
variable {x T J W L N I V Y b' K D : ℝ}

theorem two_prices (hg : 0 < g) (hl : L = Real.log (1/g)) (ll : 0 ≤ L)
    (h : 1 ≤ u^(-P.δ)*L) (s : u^(-P.δ) ≤ 1) :
    1 ≤ L ∧ 0 ≤ g*Real.exp 1 ∧ g*Real.exp 1 ≤ 1 ∧
    gOf (er (L-1)) = g*Real.exp 1 ∧ FHG.B9 P u (FHGR.Hof g) (er (L-1)) ∧
    gOf (er ((1-u^(-P.δ))*L)) = g*Real.exp 1 * Real.exp (u^(-P.δ)*L-1) ∧
    FHG.B9 P u (FHGR.Hof g) (er ((1-u^(-P.δ))*L)) := by
  have a : 1 ≤ L := h.trans (mul_le_of_le_one_left ll s)
  have b : (1-u^(-P.δ))*L ≤ L-1 := by linarith
  have c : 0 ≤ (1-u^(-P.δ))*L := mul_nonneg (sub_nonneg.mpr s) ll
  have e : FHGR.Hof g = er L := by rw [hl]; exact if_neg hg.ne'
  have z : Real.exp (-L) = g := by rw [hl,one_div,Real.log_inv,neg_neg,Real.exp_log hg]
  have k : gOf (er (L-1)) = g*Real.exp 1 := by
    rw [gOf,if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (sub_nonneg.mpr a),← z,
      ← Real.exp_add]; congr 1; ring
  have b9 : ∀ w, (1-u^(-P.δ))*L ≤ w → w ≤ L → FHG.B9 P u (FHGR.Hof g) (er w) := by
    intro w hw hw'
    rw [FHG.B9,e,← ENNReal.ofReal_mul' ll]
    exact ⟨ENNReal.ofReal_le_ofReal hw, ENNReal.ofReal_le_ofReal hw'⟩
  refine ⟨a,by positivity,?_,k,b9 _ b (by linarith),?_,b9 _ le_rfl (by linarith)⟩
  · rw [← z,← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · rw [gOf,if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal c,← z,
      ← Real.exp_add,← Real.exp_add]; congr 1; ring

def cost (P : Params) (Q : Box) (lam : Record) (u C L : ℝ) (H : ℝ≥0∞) :=
  P.p*Q.vol - C*TT P H u - (L-1)*(netCount Q lam).natAbs

def far (P : Params) (Q : Box) (u C : ℝ) := P.p*Q.vol + C*u^(2+P.σ)

theorem reference_law [FHGR.U.Item3]
    (loc : FHGR.U.LocAt M F q rk μ m u) (hc : Q.IsCube) (hs : Q.s = u)
    (ha : FHG.Adm (FHG.prm M F q μ m) (FHGR.Hof g) Q lam) (he : FHGR.U.ExtOk ext Q lam)
    (hg : 0 < g) (hl : L = Real.log (1/g))
    (l : FHG.cstar F.X.P₀ * u^F.ξ ≤ L) (ll : 0 ≤ L)
    (h : 1 ≤ u^(-F.X.P₀.δ)*L) (s : u^(-F.X.P₀.δ) ≤ 1) :
    let P := FHG.prm M F q μ m
    let Ξ := FHG.PhiOnM (FHG.Pref M F q μ u) Q ext []
    1 ≤ L ∧ 0 ≤ g*Real.exp 1 ∧ g*Real.exp 1 ≤ 1 ∧
    gOf (er (L-1)) = g*Real.exp 1 ∧
    E (cost P Q lam u F.X.Cadm L (FHGR.Hof g)) ≤ mass Q (fixed P (g*Real.exp 1) Ξ Q lam) ∧
    mass Q (fixed P (g*Real.exp 1*Real.exp (u^(-P.δ)*L-1)) Ξ Q lam) ≤
      E (far P Q u F.X.C₂) := by
  let P := FHG.prm M F q μ m
  have k : er (cstar P * u^P.ξ₁) ≤ FHGR.Hof g := by
    rw [FHGR.Hof,if_neg hg.ne',← hl]; exact ENNReal.ofReal_le_ofReal l
  obtain ⟨a,b,c,d,e,f,t⟩ := two_prices (P:=P) hg hl ll h s
  have w := strip_lower loc.low hc hs k (sub_nonneg.mpr a) e ha he
  have y := strip_upper loc.asP hc hs k t ha he
  rw [d] at w
  rw [f] at y
  exact ⟨a,b,c,d,w,y⟩

#print axioms reference_law
end FH.Gc7
