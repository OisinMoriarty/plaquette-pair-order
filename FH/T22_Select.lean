import FH.T22_Use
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

def Ready (rk : RankRule) (cs : ℕ → Case) (ws : ℕ → Wit) (es : ℕ → Flag) (n : ℕ) :=
  ∀ τ > 0, ∃ M, ∀ᶠ m in atTop,
    ∀ a : Sample rk (cs m) (ws m), ∀ u ∈ (es m).cnd.sides,
      ∃ d : ℕ, 0 < d ∧ (cs m).D / d ≤ M ∧ (d:ℝ) ≤ u ∧
        Fidelity rk (cs m) (ws m) a.mean (es m).x n d τ u

def Skip (rk : RankRule) (cs : ℕ → Case) (ws : ℕ → Wit) (es : ℕ → Flag) (n : ℕ)
    (ξ η A ε : ℝ) (v : Trial) :=
  Away rk (cs v.1) (ws v.1) (es v.1) n ξ η A ε v.2

theorem skip (hf : X.Ok) (h : FixOk (XF X Cs ps)) (hm : FH.U.MeasOk rk)
    (b : Good (XF X Cs ps) η A)
    (r : V22.Run rk (XF X Cs ps) Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (v : V22.Regular cs) (e : Ready rk cs ws es n) :
    ∃ ε > 0, Keeps rk cs ws (Skip rk cs ws es n (XF X Cs ps).d η A ε) := by
  let Y := XF X Cs ps
  have sq := r.normal.sq.old
  obtain ⟨τ,pt,t⟩ := tiny (sigma h) (R12.ratioK Y) n
  obtain ⟨M,y⟩ := e τ pt
  obtain ⟨ε,pe,g⟩ := fine (sigma h) (R12.ratioK Y) n M
  refine ⟨ε,pe,?_⟩
  filter_upwards [sq.top.eventually_ge_atTop 512,
    sq.top.eventually_ge_atTop (R12.ratioK Y*(256*2^n)),y] with m d1 d2 z a
  have s := (sq.pri m).same
  have p := one_pos.trans (v.large m)
  have h₁ := (v.broad m).amplitude hf s (sq.rate m) (v.large m)
  have x := (r.fails m).extra
  refine S22.low a hm (sq.pri m).c11 (r.normal.evm m) (by rw [s.2.2.1];exact sigma h)
    x p ?_
  intro u hu
  obtain ⟨d,l,i,j,k⟩ := z a u hu
  exact ⟨d,_,_,τ,(reach h b.large p s x hu).plan h b s h₁ x pe.le pt t g d1 d2 l i j,k⟩

#print axioms skip
end FH.T22
