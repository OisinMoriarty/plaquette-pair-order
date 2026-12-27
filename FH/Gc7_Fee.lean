/-
FH.Gc7_Fee. The rate change pays for prescribed pins while the edge increment pays the field cost.
-/
import FH.Gc7_Edge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
def fee (Q : Box) (G : FHG.Graph) (Fl : List FHG.Flag) (g : ℝ) (b : Fin 3 → ℝ) : ℝ≥0∞ :=
  E (-price Q G + reward Fl) * er (g ^ FHG.nSrc Q G * Real.exp (edge Q G b))

theorem fee_exact (Q : Box) (G : FHG.Graph) (Fl : List FHG.Flag) (g : ℝ) (b : Fin 3 → ℝ) :
    fee Q G Fl g b = E (edge Q G b - price Q G + reward Fl) * er (g ^ FHG.nSrc Q G) := by
  rw [fee,ENNReal.ofReal_mul' (Real.exp_pos _).le,mul_comm (er _),← mul_assoc]
  change E _ * E _ * _ = _
  rw [← BP.E_add]
  congr 2;ring

theorem fee_ne (Q : Box) (G : FHG.Graph) (Fl : List FHG.Flag) (g : ℝ) (b : Fin 3 → ℝ) :
    fee Q G Fl g b ≠ ⊤ := ENNReal.mul_ne_top (E_ne _) ENNReal.ofReal_ne_top

theorem fee_bound (h : FHG.GraphOk Q G) (hy : y.nm ≤ 1/24)
    (g0 : 0 ≤ g) (g1 : g ≤ 1) (ch : ∀ i, 1 ≤ (G.edge i).charge)
    (dl : Q.s ^ (-P.δ) ≤ 1) (r1 : 1 ≤ r) (flags : FHG.FlagsOk P r Q.s Q Fl) :
    fee Q G Fl g y.vec ≤ E Q.vol := by
  have p := full_price h hy
  have z : 0 ≤ price Q (FHGR.lowG G) := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact ite_nonneg (sub_nonneg.mpr (ch i)) le_rfl
  have u : reward Fl ≤ Q.vol := by
    have a := BP.reward_le r1 dl ((T.flagsOk_iff _ _ _ _ _).mp flags)
    rw [BP.reward,List.map_map] at a
    exact a
  rw [fee_exact]
  refine le_trans (mul_le_of_le_one_right (zero_le _) (ENNReal.ofReal_le_one.mpr
    (pow_le_one₀ g0 g1))) (E_le ?_)
  linarith

theorem fee_cut (h : FHG.GraphOk Q G) (hy : y.nm ≤ 1/24) (Fl : List FHG.Flag)
    (g : ℝ) : fee Q G Fl g y.vec * E (FHG.nSrc Q G) ≤
      fee Q (FHGR.lowG G) Fl (g*Real.exp 1) 0 := by
  rw [fee_exact,fee_exact,flat,mul_pow,← Real.exp_nat_mul,mul_one,
    ENNReal.ofReal_mul' (Real.exp_pos _).le,mul_assoc]
  change E _ * _ ≤ E (0 - price Q (FHGR.lowG G) + reward Fl) *
    (er (g ^ FHG.nSrc Q G) * E (FHG.nSrc Q G))
  exact mul_le_mul_right' (E_le (by linarith only [full_price h hy])) _
#print axioms fee_bound
#print axioms fee_cut
end FH.Gc7
