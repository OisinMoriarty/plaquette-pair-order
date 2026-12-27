import FH.S22_Stage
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

theorem Stage.charge (h : Stage c u ξ M d)
    (hc : R22.Complete c w fl J ε) (he : 0 ≤ ε)
    (hf : Decay J ξ η A) (e : w.Q.deep X₀ (ξ*c.D)) (o : Fin 3)
    (hb : 0 < b) (ht : 0 < t) (wa : (a:ℝ) ≤ 2*(u/t)) (wb : (b:ℝ) ≤ 2*(u/t)) :
    dens / u^3 * ∑ p ∈ near w.Q o X₀ u h.pos a hb,
      (bulk (watch c w) o d a b fl p / unit c)^2 ≤
      price (u/c.D) t A η M ε := by
  obtain ⟨j,g⟩ := hf.localize hc e h.base h.short h.margin
  have m := (nearby hc.thick e h.base.le h.center o h.pos a hb).bill hc j
  simp only [div_pow,←Finset.sum_div]
  have hv := volume_pos hc.thick
  have r := h.base
  have p := h.top
  have z := dens_pos
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right m (sq_nonneg _))
    (by positivity)).trans ?_
  rw [normalize h.top h.base h.pos hv]
  unfold price
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · have y : c.D^3 / w.Q.vol ≤ 4 := hc.eq ▸ volume_bound hc.thick
    refine mul_le_mul ?_ g (FHE.en_nn _ _) (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 2))
      (area_bound wa wb r ht p) (sq_nonneg _) (by norm_num)).trans_eq ?_
    ring
  · refine mul_le_mul_of_nonneg_right (mul_le_mul
      (h.card_cost hc.thick.cube hc.eq hb o X₀ a)
      (pow_le_pow_left₀ (by positivity) h.lo 2) (sq_nonneg _) (by norm_num)) he

#print axioms Stage.charge
end FH.S22
