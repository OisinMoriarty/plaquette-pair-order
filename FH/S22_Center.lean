import FH.S22_Basin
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

def center (c : Case) (w : Wit) (fl : FreeList) (W₀ : R12.Panel) (d : ℕ) (V : Box) :=
  bulk (watch c w) W₀.dir d W₀.along W₀.tall fl (W₀.index V)

theorem Stage.env (h : Stage c u ξ M d)
    (hc : R22.Complete c w fl J ε) (he : 0 ≤ ε)
    (hf : Decay J ξ η A) (e : w.Q.deep X₀ (ξ*c.D))
    (hw : ∀ v, R12.Fits W₀ (cand ph X₀ u v) tile)
    (hb : 0 < W₀.tall) (ht : 1 ≤ t)
    (wa : (W₀.along:ℝ) ≤ 2*(u/t)) (wb : (W₀.tall:ℝ) ≤ 2*(u/t)) :
    R12.Env (1/8) u (fun v => er ((S22.center c w fl W₀ d (cand ph X₀ u v) / unit c)^2))
      (er (price (u/c.D) t A η M ε)) := by
  refine R12.Env.cost ?_ (ENNReal.ofReal_le_ofReal (h.charge hc he hf e W₀.dir hb
    (one_pos.trans_le ht) wa wb))
  exact R12.scatter (J:=1) (κ₀:=1/8) (by norm_num) (by norm_num) le_rfl h.base
    (by rw [one_mul]) W₀ X₀ ph _ (fun _ => sq_nonneg _)
    (Eventually.of_forall (fun v hv => ⟨h.active e (hw v) hv hb ht wa wb,le_rfl⟩))

#print axioms Stage.env
end FH.S22
