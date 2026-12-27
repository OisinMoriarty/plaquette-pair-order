import FH.S22_Tiny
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

theorem Terms.rem_le (h : Terms c u L η A) (he : 0 ≤ ε) (M : ℝ) :
    rem M ε (u/c.D) ≤ tax L M * ε := by
  have a : 0 < u/c.D := div_pos h.pos h.parent
  have x : (u/c.D)⁻¹ ≤ L := by rw [inv_div];exact h.low
  unfold rem tax
  rw [←mul_assoc]
  have z := dens_pos
  gcongr

theorem Terms.bill (h : Terms c u L η A) (he : 0 ≤ ε) (ht : 0 < t) (hn : t ≤ 2^n)
    (hs : Tiny c.P.σ L n τ) (hf : Fine c.P.σ L n M ε) :
    fee c u t * (price (u/c.D) t A η M ε + τ^2) ≤
      3 * (rate c.P.σ t * reserve c.P.σ) := by
  have f : fee c u t ≤ rate c.P.σ t * (((2:ℝ)^n)^4*L^4) :=
    (h.fee_le ht).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hn _) (by positivity))
      (rate_pos _ ht).le)
  have p := mul_le_mul_of_nonneg_left hs (rate_pos c.P.σ ht).le
  have q := mul_le_mul_of_nonneg_left hf (rate_pos c.P.σ ht).le
  have a := h.funded ht
  have b := mul_le_mul_of_nonneg_right f (sq_nonneg τ)
  have r := dens_pos
  have x : 0 ≤ L := (div_pos h.parent h.pos).le.trans h.low
  have e := (mul_le_mul_of_nonneg_left (h.rem_le he M) (fee_pos h.parent h.pos ht).le).trans
    (mul_le_mul_of_nonneg_right f (by unfold tax;positivity))
  rw [price_eq]
  linarith only [p,q,a,b,e]

#print axioms Terms.bill
end FH.S22
