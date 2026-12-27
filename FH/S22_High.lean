import FH.S22_Risk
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
variable {f : Flag}

def Exact (rk : RankRule) (c : Case) (w : Wit) (μ : Mean) (f : Flag) (n : ℕ)
    (ξ η A ε : ℝ) :=
  ∀ u ∈ f.cnd.sides, ∃ (d : ℕ) (L M τ : ℝ), Plan c w f.x n d ξ η A L M ε τ u ∧
    Fidelity rk c w μ f.x n d τ u

theorem low (h : Sample rk c w) (hm : FH.U.MeasOk rk)
    (hΦ : FH.U.PotOkM c.P.ε₀ c.Φ) (hev : FM w.ev)
    (s : c.P.σ < 1) (e : ExtraOkv c w.Q (ξ*c.D) f) (p : 0 < c.D)
    (x : Exact rk c w h.mean f n ξ η A ε) :
    Risk h.mean (Away rk c w f n ξ η A ε) (1/32) := by
  have r : 0 < f.r := by
    by_contra! d
    have z := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(c.P.K:ℝ)^2 by positivity) d
    linarith [e.2.2.2.2]
  refine away h hm (FH.U.EC_le_of_at hm c w hΦ hev h.nz h.fin f.cnd r
    (mask_jm hm c w ξ η A ε n) fun u hu => ?_)
  obtain ⟨d,L,M,τ,u',p'⟩ := x u hu
  exact R12.phase_bound h e.1 _ (fun ph _ => u'.actual s p' ph)

#print axioms low
end FH.S22
