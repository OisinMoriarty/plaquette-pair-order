import FH.HX_UM
import FH.RT_Field
import FH.An_Link

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
open FH FH.HX.U FH.RiskT
open FHG (Fld tbox tvol THist)
open Classical
variable {P : Params} {d J n : ℕ} {g ε : ℝ} {y : Fld} {Φ : FHG.MPot}
  {G : FHG.Graph} {w : Word}

theorem edge_bound (hg : FHG.GraphOkT d J G) (hy : y.nm ≤ 1/4) :
    |FHG.edgeXT G y.vec| ≤ (G.E:ℝ) := by
  unfold FHG.edgeXT
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (1:ℝ)) fun i _ => ?_).trans_eq (by simp))
  dsimp only
  obtain ⟨a,b,c⟩ := FHG.Anchor.step_size (hg.kind i)
  rw [abs_sub_comm] at a b c
  have p (j : Fin 3) {r : ℝ} (h : |r| ≤ 1) : |r * y.vec j| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_mul h ((BR.abs_le_n3 _ _).trans ((vec_bd y).trans hy))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have m : |((G.edge i).ne:ℝ)| ≤ 1 := by
    rcases hg.lab i with e|e|e <;> norm_num [e]
  rw [abs_mul]
  refine (mul_le_mul m ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (p 0 (by exact_mod_cast a)) (p 1 (by exact_mod_cast b))))
    (p 2 c))) (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem cells (hd : 0 < d) : ((FHG.tcells d J).card : ℝ) = tvol d J := by
  rw [FHG.tcells,Finset.card_product,sites_c hd,Int.card_Ico]
  simp [tvol,sq]

theorem occ (hd : 0 < d) (fl : FreeList) :
    |(THist.mk d J w G fl).occ| ≤ 2 * tvol d J := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ))
    (b := (J:ℝ)) (C := 2 * (tbox d 1).sites.card)
    (f := fun t => (count (tbox d 1).sites (wordAt w (THist.mk d J w G fl).acts t) : ℝ))
    fun t _ => FH.P.cnt_bd _ _
  rw [sub_zero,abs_of_nonneg (Nat.cast_nonneg J),sites_c hd] at h
  exact h.trans_eq (by unfold tvol; push_cast; ring)

def baseCost (τ : ℝ) := 4 * |τ| + 9

def energy (P : Params) (y : Fld) (Φ : FHG.MPot) (h : FHG.THist) :=
  P.τ * P.μ * h.occ + ∑ i, y.vec i * current P (tbox h.d h.J) h.fl.2.2 h.occ i +
    FHG.PhiT Φ h.d h.J h.w h.base h.G.marks

theorem energy_bound (hd : 0 < d) (hj : 0 < J) (hμ : |P.μ| ≤ 2)
    (hν : |P.ν| ≤ 6) (hy : y.nm ≤ 1/4) (hp : PotM ε Φ) (he : ε ≤ 1)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    |energy P y Φ ⟨d,J,w,G,⟨n,ts,ev⟩⟩| ≤ baseCost P.τ * tvol d J + 2*n := by
  let h := THist.mk d J w G ⟨n,ts,ev⟩
  have v : 0 ≤ tvol d J := by unfold tvol; positivity
  have a : |P.τ * P.μ * h.occ| ≤ |P.τ| * 2 * (2*tvol d J) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hμ (abs_nonneg _)) (occ hd _)
      (abs_nonneg _) (by positivity)
  have p := PhiT_bdM hp d J w h.base G.marks
  rw [cells hd] at p
  have o : occupation (tbox d J) w h.acts = h.occ := by
    simp only [occupation,Box.t1,THist.occ,h,tbox,if_pos hj,zero_add,Box.sites]
  have c := current_err hν y (tbox d J) ev w h.acts
  rw [o, show (tbox d J).vol = tvol d J by simp [Box.vol,tbox,hj,tvol,sq]] at c
  have z := c.trans (mul_le_mul_of_nonneg_right (hy.trans (by norm_num : (1:ℝ)/4 ≤ 1))
    (by positivity))
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a z))
    (p.trans (mul_le_mul_of_nonneg_left he v))).trans ?_)
  unfold baseCost; ring_nf; exact le_rfl

#print axioms edge_bound
#print axioms cells
#print axioms occ
#print axioms energy_bound
end P84T
