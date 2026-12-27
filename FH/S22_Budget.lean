import FH.S22_Cover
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

def purse (σ : ℝ) (j : ℕ) := 12 * rate σ (2^j) * reserve σ

def cap (c : Case) (u τ : ℝ) (j : ℕ) (v : ℝ) :=
  (4 * fee c u (2^j)) * ((v/unit c)^2 + τ^2)

theorem cap_nn (h : 0 < c.D) (r : 0 < u) (τ : ℝ) (j : ℕ) (v : ℝ) :
    0 ≤ cap c u τ j v := by
  have f := fee_pos h r (by positivity : (0:ℝ) < 2^j)
  unfold cap
  positivity

theorem Plan.budget (h : Plan c w X₀ n d ξ η A L M ε τ u)
    (g : Guard c w ξ η A ε fl) (k : Cover W₀ ph X₀ u j tile) (i : j ≤ n) :
    R12.Env (1/8) u (fun v => er (cap c u τ j
      (center c w fl W₀ d (cand ph X₀ u v)))) (er (purse c.P.σ j)) := by
  have t : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have v := h.stage.centered g h.ε0 h.depth k.fits k.b t k.left k.right
  have e := h.terms.bill h.ε0 (one_pos.trans_le t)
    (pow_le_pow_right₀ (by norm_num) i) h.tiny h.fine
  have p := fee_pos h.stage.top h.stage.base (one_pos.trans_le t)
  have a := price_nn (div_pos h.stage.base h.stage.top) (one_pos.trans_le t)
    h.terms.cost η M h.ε0
  refine (envMul (envAdd v h.stage.base a (sq_nonneg τ))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) p.le)).cost (ENNReal.ofReal_le_ofReal ?_)
  unfold purse
  linarith only [e]

#print axioms Plan.budget
end FH.S22
