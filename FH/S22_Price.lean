import FH.S22_Inspect
import FH.S22_Bill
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

theorem Stage.centered (h : Stage c u ξ M d) (g : Guard c w ξ η A ε fl)
    (he : 0 ≤ ε) (e : w.Q.deep X₀ (ξ*c.D))
    (hw : ∀ v, R12.Fits W₀ (cand ph X₀ u v) tile)
    (hb : 0 < W₀.tall) (ht : 1 ≤ t)
    (wa : (W₀.along:ℝ) ≤ 2*(u/t)) (wb : (W₀.tall:ℝ) ≤ 2*(u/t)) :
    R12.Env (1/8) u (fun v => er ((S22.center c w fl W₀ d (cand ph X₀ u v) / unit c)^2))
      (er (price (u/c.D) t A η M ε)) := by
  have r := g.pass h.pos hb W₀.dir W₀.along (near w.Q W₀.dir X₀ u h.pos W₀.along hb)
    (dens/u^3) (price (u/c.D) t A η M ε) (div_pos dens_pos (pow_pos h.base _))
    (fun _ _ hc hf => h.charge hc he hf e W₀.dir hb (one_pos.trans_le ht) wa wb)
  refine R12.Env.cost ?_ (ENNReal.ofReal_le_ofReal r)
  exact R12.scatter (J:=1) (κ₀:=1/8) (by norm_num) (by norm_num) le_rfl h.base
    (by rw [one_mul]) W₀ X₀ ph _ (fun _ => sq_nonneg _)
    (Eventually.of_forall (fun v hv => ⟨h.active e (hw v) hv hb ht wa wb,le_rfl⟩))

theorem price_nn (hd : 0 < u) (ht : 0 < t) (ha : 0 ≤ A) (η M : ℝ)
    (e : 0 ≤ ε) : 0 ≤ price u t A η M ε := by
  have x := dens_pos
  unfold price
  positivity

#print axioms Stage.centered
end FH.S22
