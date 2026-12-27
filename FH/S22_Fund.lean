import FH.S22_Return
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
variable {ph : Phase} {X₀ v₀ : V3} {u ξ ρ η : ℝ} {W₀ : FH.QG.SH.Avg.Patch} {tile : Tile}

def reserve (σ : ℝ) := (1 - (2:ℝ)^(σ-1))/262144

theorem reserve_pos (s : σ < 1) : 0 < reserve σ :=
  div_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (sub_neg.mpr s))) (by norm_num)

def Fund (γ σ η A K : ℝ) := ∀ z : ℝ, 0 < z → z ≤ 2/K →
  128 * dens * A * z^(2*γ-1+η) ≤ reserve σ

theorem fund_large (g : 0 < 2*γ-1+η) (s : σ < 1) (A : ℝ) :
    ∀ᶠ K in atTop, Fund γ σ η A K := by
  have e : Tendsto (fun z : ℝ => 128 * dens * A * z^(2*γ-1+η)) (𝓝 0) (𝓝 0) := by
    have v := (continuous_const (y := 128*dens*A) |>.mul (continuous_id'.rpow_const (fun _ => Or.inr g.le))).tendsto (0:ℝ)
    simpa [Real.zero_rpow g.ne'] using v
  obtain ⟨δ,a,b⟩ := Metric.eventually_nhds_iff.mp (e.eventually (gt_mem_nhds (reserve_pos s)))
  have u : Tendsto (fun K : ℝ => 2/K) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [u.eventually (gt_mem_nhds a)] with K t z p q
  refine le_of_lt (b ?_)
  rw [Real.dist_eq,sub_zero,abs_of_pos p]; exact q.trans_lt t

#print axioms fund_large
end FH.S22
