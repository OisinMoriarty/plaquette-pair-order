import FH.S22_Volume
import FH.S22_Sum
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
variable {hd : 0 < d} {hb : 0 < b}

theorem control_prism (h : R22.Complete c w fl J ε) (hd : 0 < d) (hb : 0 < b)
    (z : Nested w.Q (prism o p hd a hb)) :
    Controlled c w fl J ε o (prism o p hd a hb) := by
  unfold prism at *
  split_ifs at z ⊢ <;> exact h.bound _ _ _ _ _ _ z

theorem Over.charge (e : Over w.Q S o hd a hb x s) (h : R22.Complete c w fl J ε)
    (j : FHE.L2v (FHE.Qs s x) J) :
    (∑ p ∈ S, R22.scaled c w fl o (prism o p hd a hb)^2) ≤
      2*(((d:ℝ)*a*b)^2/w.Q.vol)*FHE.en (FHE.Qs s x) J + S.card*ε := by
  refine (Finset.sum_le_sum (fun p hp => control_prism h hd hb (e.nested p hp))).trans ?_
  simp only [prism_vol,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ←Finset.sum_mul,←Finset.mul_sum]
  refine add_le_add ?_ le_rfl
  have t := volume_pos h.thick
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (e.energy h.thick j) (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq ?_
  ring

theorem Over.bill (e : Over w.Q S o hd a hb x s) (h : R22.Complete c w fl J ε)
    (j : FHE.L2v (FHE.Qs s x) J) :
    (∑ p ∈ S, bulk (watch c w) o d a b fl p ^ 2) ≤
      (M22.stock c / d)^2 *
        (2*(((d:ℝ)*a*b)^2/w.Q.vol)*FHE.en (FHE.Qs s x) J + S.card*ε) := by
  have p : 0 < c.D := by rw [←h.eq];exact h.thick.left.1
  have t : 0 < M22.stock c := mul_pos (amp_pos _ _ p) (pow_pos p _)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (e.charge h j) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [reading _ _ _ hd a hb,R22.scaled]
  field_simp

#print axioms Over.bill
end FH.S22
