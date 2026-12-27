import FH.U22_Axis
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

theorem cutoff (h : FixOk Y₀) (z : Factors) (τ : ℝ) (n : ℕ) :
    ∃ δ > 0, δ ≤ 1/(R12.ratioK Y₀ * 2^n) ∧
      ∀ᶠ D : ℝ in atTop, 1 ≤ δ*D ∧
        ∀ j < n, weight Y₀ τ * axisPrice z D Y₀.P₀.γ Y₀.P₀.σ δ ≤ purse Y₀.P₀.σ j := by
  have p := R12.ratioK_pos h
  have g : Tendsto (fun d : ℝ => weight Y₀ τ * (base z * d)) (𝓝[>] 0) (𝓝 0) := by
    have y : Continuous (fun d : ℝ => weight Y₀ τ * (base z * d)) := by fun_prop
    simpa using (y.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have y := (eventually_all_finset (Finset.range n)).mpr (fun j _ =>
    g.eventually (gt_mem_nhds (purse_pos (sigma h) j)))
  have b : ∀ᶠ d in 𝓝[>] (0:ℝ), d ≤ 1/(R12.ratioK Y₀ * 2^n) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0) tendsto_id).eventually_le_const
      (by positivity)
  obtain ⟨δ,a,l,t⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (b.and y)).exists
  have d : 0 < δ := a
  refine ⟨δ,d,l,?_⟩
  have r := (eventually_all_finset (Finset.range n)).mpr
    (fun j hj => (vanishes h z τ δ).eventually_le_const (t j hj))
  filter_upwards [r,eventually_ge_atTop (1/δ)] with D e x
  exact ⟨by rw [mul_comm];exact (div_le_iff₀ d).mp x,fun j v => e j (Finset.mem_range.mpr v)⟩

#print axioms cutoff
end FH.U22
