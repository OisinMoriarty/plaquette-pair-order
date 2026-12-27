import FH.U22_Realize
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22 FH.T22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y₀ : Fixd} {P : Params} {c : Case} {w : Wit} {f₀ : Flag}
    {h₀ : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A B C D L M N K U V₀ q₀ t r u α β γ δ σ η κ ζ ε τ ξ kmax cq Cq Df0 CA : ℝ}
    {n j k d m l a b : ℕ} {p q z : Pos} {S : Finset Pos} {o : Fin 3}
    {F : Field} {H : Observer} {e f g W : Sheet} {R : Patch} {T : Tile}
    {ph : Phase} {X₀ v₀ : V3} {W₀ : R12.Panel}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q₁ : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞} {X₁ : FHG.Fix3} {Cs ps : ℝ}
variable {s : ℝ}
variable {Z₀ : Factors}

theorem edges (hx : X₁.Ok) (hy : FixOk (XF X₁ Cs ps)) (hm : FH.U.MeasOk rule)
    (hk : 96/X₁.X.d ≤ X₁.X.P₀.K) (ht : Moments rule X₁ Cs ps)
    (kmax cq Cq : ℝ) : Edges rule (XF X₁ Cs ps) kmax cq Cq := by
  let Y := XF X₁ Cs ps
  let CA := V22.allowance Y
  let M := countPrice Y CA
  have a : 0 < CA := by unfold CA V22.allowance;linarith [hy.pos.2.2.2.2.2.1]
  obtain ⟨α,ha,B,hb,C,hc,tests⟩ := ht
  change Tested rule X₁ Cs ps α B C at tests
  obtain ⟨ε,he⟩ := strong ha.le
  refine ⟨256,?_⟩
  intro Df0 cs ws es q q₀ ℓ md gg hd r v n τ t
  have y := r.normal
  have z := y.sq.old
  have p := r.positive
  obtain ⟨δ,d₁,d₂,ev⟩ := cutoff hy (factors Y α B C M ε q₀ CA) τ n
  refine ⟨2/δ,?_⟩
  filter_upwards [tests.season hx hy hm ha hb hc hd p y,
    z.top.eventually_ge_atTop (R12.ratioK Y * Y.P₀.B),z.top.eventually_ge_atTop (64/(Y.d/2)),
    z.top.eventually (FH.QG.SH.Gauge.setup hy hc he.pos),z.top.eventually ev]
    with m h₁ h₂ h₃ h₄ g
  have ok : Prepared Y (cs m) (ws m) (FH.QG.SH.Gauge.eta (cs m) md q₀)
      (gg m) α B C M ε :=
    ⟨hy,FH.K.rkK_ok b₀,(y.ok m).cube,y.capb m,countPrice_pos hy CA,half_pos hy.dd.1,
     by norm_num,he,h₂,h₃,h₄,h₁⟩
  have amp := (v.broad m).amplitude hx (z.pri m).same (z.rate m) (v.large m)
  intro sample u hu
  exact realize ok p a (y.small m) (branch r m) hk (r.fails m).extra
    t amp d₁ d₂ g.1 g.2 sample hu

#print axioms edges
end FH.U22
