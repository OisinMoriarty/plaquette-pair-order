import FH.T22_Edges
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {c : Case} {w : Wit} {f : Flag}
    {h : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k d : ℕ}
    {q : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {X : FHG.Fix3} {Cs ps B L M N τ r ξ Z : ℝ} {l : FluxSys} {U : Ultrafilter Trial}

structure Reach (Y : Fixd) (c : Case) (u : ℝ) : Prop where
  base : 0 < c.D
  side : 0 < u
  parent : u ≤ c.D
  lower : c.D ≤ R12.ratioK Y * u
  upper : u / c.D ≤ 2 / c.P.K
  short : 12*(u/c.D) ≤ Y.d/4

theorem reach (h : FixOk Y) (hk : 96 / Y.d ≤ Y.P₀.K) (v : 0 < c.D)
    (s : SameP Y.P₀ c.P) (e : ExtraOkv c w.Q (Y.d*c.D) f) (g : u ∈ f.cnd.sides) :
    Reach Y c u := by
  have k : c.P.K = Y.P₀.K := s.2.2.2.2.2.2.2.2.2
  have a : 256 ≤ (c.P.K:ℝ) := by rw [k]; exact_mod_cast h.kk.2.1
  have b : 0 < (c.P.K:ℝ) := by linarith
  have p : 0 < f.r := by
    by_contra! d
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(c.P.K:ℝ)^2 by positivity) d
    linarith [e.2.2.2.2]
  have z : f.r ≤ u ∧ u ≤ 2*f.r := by
    unfold Cnd.sides at g
    split at g
    · exact g
    · have : u = f.r := g
      constructor <;> linarith
  have t := p.trans_le z.1
  have x : u * c.P.K ≤ 2*c.D :=
    by linarith [mul_le_mul_of_nonneg_right z.2 b.le,e.2.2.2.1]
  refine ⟨v,t,by linarith [mul_le_mul_of_nonneg_left a t.le],?_,
    (div_le_div_iff₀ v b).mpr x,?_⟩
  · rw [R12.ratioK,←k]
    exact e.2.2.2.2.trans (mul_le_mul_of_nonneg_left z.1 (by positivity))
  · rw [←k,div_le_iff₀ h.dd.1] at hk
    refine (mul_le_mul_of_nonneg_left ((div_le_div_iff₀ v b).mpr x)
      (by norm_num : (0:ℝ) ≤ 12)).trans ?_
    rw [←mul_div_assoc,div_le_iff₀ b]
    linarith

#print axioms reach
end FH.T22
