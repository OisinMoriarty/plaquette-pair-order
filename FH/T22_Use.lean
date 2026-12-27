import FH.T22_Reach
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

theorem Reach.terms (z : Reach Y c u) (h : FixOk Y) (b : Good Y η A)
    (s : SameP Y.P₀ c.P) (g : c.a = primary c) : Terms c u (R12.ratioK Y) η A := by
  refine ⟨z.base,g,?_,z.side,z.parent,(div_le_iff₀ z.side).mpr z.lower,z.upper,b.cost,?_⟩
  · rw [s.2.1]; exact (gamma h).le
  rw [s.2.1,s.2.2.1,s.2.2.2.2.2.2.2.2.2]
  exact b.fund

theorem Reach.plan (z : Reach Y c u) (h : FixOk Y) (b : Good Y η A)
    (s : SameP Y.P₀ c.P) (g : c.a = primary c) (e : ExtraOkv c w.Q (Y.d*c.D) f)
    (p : 0 ≤ ε) (y : 0 < τ)
    (t : Tiny Y.P₀.σ (R12.ratioK Y) n τ) (j : Fine Y.P₀.σ (R12.ratioK Y) n M ε)
    (d1 : 512 ≤ c.D) (d2 : R12.ratioK Y * (256*2^n) ≤ c.D)
    (a : 0 < d) (l : c.D / d ≤ M) (r : (d:ℝ) ≤ u) :
    Plan c w f.x n d Y.d η A (R12.ratioK Y) M ε τ u := by
  have v := le_of_mul_le_mul_left (d2.trans z.lower) (R12.ratioK_pos h)
  have m : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  refine ⟨⟨d1,by linarith,a,l,r,z.short⟩,e.2.1,z.terms h b s g,p,y,?_,?_,
    (le_div_iff₀ (by positivity)).mpr v⟩
  · rwa [s.2.2.1]
  · rwa [s.2.2.1]

#print axioms Reach.plan
end FH.T22
