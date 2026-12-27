import FH.S22_Miss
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
variable {τ : ℝ} {Y : Fixd} {P : Params}

theorem charged_mono {f g : FreeList → V3 → ℝ≥0∞} (h : R12.Charged μ κ u f C)
    (hg : ∀ fl v, g fl v ≤ f fl v) : R12.Charged μ κ u g C := by
  obtain ⟨a,y,m,b,r⟩ := h
  exact ⟨a,y,m,b,fun fl x => (r fl x).shrink (Eventually.of_forall (hg fl))⟩

theorem Plan.extra_cost (h : Plan c w X₀ n d ξ η A L M ε τ u)
    (k : Cover W₀ ph X₀ u j tile) (i : j ≤ n) (s : c.P.σ < 1) (μ : Mean) :
    R12.Charged μ (1/8) u (fun fl v =>
      extra c w W₀ j d ξ η A ε τ fl (cand ph X₀ u v)) (purse c.P.σ j) := by
  refine R12.Charged.from_paid (Paid.const μ (purse_pos s j).le) ?_
  intro fl _
  by_cases g : Guard c w ξ η A ε fl
  · simp only [extra,if_pos g]
    exact h.budget g k i
  simp only [extra,if_neg g]
  exact (R12.Env.zero _ _).cost (zero_le _)

theorem Plan.combine (h : Plan c w X₀ n d ξ η A L M ε τ u)
    (k : Cover W₀ ph X₀ u j tile) (i : j ≤ n) (s : c.P.σ < 1)
    (f : R12.Charged μ (1/8) u (fun fl v =>
      miss rk c w W₀ d τ tile fl (cand ph X₀ u v)) (purse c.P.σ j)) :
    R12.Charged μ (1/8) u (fun fl v =>
      bound rk c w ξ η A ε j tile (w.h fl) (cand ph X₀ u v)) (2 * purse c.P.σ j) := by
  rw [two_mul]
  exact charged_mono ((h.extra_cost k i s μ).add f)
    (fun fl v => bound_le h.stage.top (Q:=cand ph X₀ u v) h.stage.base rk w fl ξ η A ε τ j d _ _)

#print axioms Plan.combine
end FH.S22
