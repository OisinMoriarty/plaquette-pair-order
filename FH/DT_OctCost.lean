/-
Total area cost of adaptive cubes. A linear bound on the volume near interfaces at each scale gives precisely the m³ s^(σ−1) budget.
-/
import FH.DT_OctBox
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

def bad (m j : ℕ) (G : Pad → Prop) : Finset Spot :=
  (space m).filter fun u => ¬ ((cell u j).Fits m ∧ G (cell u j))

def Sparse (m i : ℕ) (G : Pad → Prop) (C : ℝ) : Prop :=
  ∀ j, 8 ≤ j → j ≤ i → ((bad m j G).card:ℝ) ≤
    C * ((m:ℝ)^3 / (2:ℝ)^i) * (2:ℝ)^j

def tier (m i j : ℕ) (G : Pad → Prop) : Finset Spot :=
  (space m).filter fun u => level m i G u = j

theorem tier_size (s : Sparse m i G C) (c : 1 ≤ C) (a : 8 ≤ i) (b : j ≤ i) :
    ((tier m i j G).card:ℝ) ≤ (256*C) * ((m:ℝ)^3 / (2:ℝ)^i) * (2:ℝ)^j := by
  rcases b.eq_or_lt with rfl|h
  · rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 256*C))
    have u := Finset.card_le_card (Finset.filter_subset (fun v => level m j G v = j) (space m))
    rw [card_space] at u
    exact_mod_cast u
  let k := max 8 (j+1)
  have hk : k ≤ i := max_le a h
  have kj : j < k := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
  have g : tier m i j G ⊆ bad m k G := by
    intro v hv
    obtain ⟨hv,e⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_filter.2 ⟨hv,fun p => ?_⟩
    have f : k ≤ level m i G v :=
      pick_max hk ⟨p.1,Or.inr ⟨le_max_left _ _,p.2⟩⟩
    omega
  have k8 : 8 ≤ k := le_max_left _ _
  have kk : k ≤ 8+j := by unfold k; omega
  refine le_trans (b:=((bad m k G).card:ℝ)) (by exact_mod_cast Finset.card_le_card g)
    ((s k k8 hk).trans ?_)
  have u : (2:ℝ)^k ≤ 256 * (2:ℝ)^j := by
    rw [show (256:ℝ) = 2^8 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) kk
  exact (mul_le_mul_of_nonneg_left u (show 0 ≤ C*((m:ℝ)^3/(2:ℝ)^i) by positivity)).trans_eq (by ring)

def density (σ : ℝ) (j : ℕ) := ((2:ℝ)^j)^σ / (2:ℝ)^j

theorem tier_sum (m i : ℕ) (G : Pad → Prop) (σ : ℝ) :
    weightCost Pad.box (leaves m i G) σ =
      ∑ j ∈ Finset.range (i+1), ((tier m i j G).card:ℝ) * density σ j := by
  have e (p : Pad) : p.box.s ^ (2+σ) = (p.side:ℝ)^3 * density σ p.j := by
    have u : 0 < (p.side:ℝ) := by exact_mod_cast p.pos
    rw [Pad.width,Real.rpow_add u,Real.rpow_two]
    unfold density Pad.side
    push_cast
    field_simp
  unfold weightCost
  rw [Finset.sum_congr rfl (g:=fun p => (p.side:ℝ)^3 * density σ p.j) (fun p _ => e p),
    transfer m i G (fun p => density σ p.j),
    ← Finset.sum_fiberwise_of_maps_to (t:=Finset.range (i+1)) (g:=level m i G)
      (fun _ _ => Finset.mem_range.2 (Nat.lt_succ_of_le level_le))]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ∑ u ∈ tier m i j G, density σ (level m i G u) = _
  rw [Finset.sum_congr (s₁:=tier m i j G) (f:=fun u => density σ (level m i G u)) rfl (g:=fun _ => density σ j) (fun u hu =>
    congrArg (density σ) (Finset.mem_filter.1 hu).2),Finset.sum_const,nsmul_eq_mul]

theorem dyadic_sum (hσ : 0 < σ) (i : ℕ) :
    ∑ j ∈ Finset.range (i+1), ((2:ℝ)^j)^σ ≤ Net.geom σ * ((2:ℝ)^i)^σ := by
  induction i with
  | zero =>
    simpa using Net.geom_one hσ
  | succ i ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add ih le_rfl).trans_eq ?_
    rw [pow_succ,Real.mul_rpow (by positivity) (by norm_num)]
    have h : 0 < (2:ℝ)^σ-1 := sub_pos.2 (Real.one_lt_rpow (by norm_num) hσ)
    unfold Net.geom
    field_simp
    ring

theorem cost_raw (s : Sparse m i G C) (c : 1 ≤ C) (a : 8 ≤ i) (hσ : 0 < σ) :
    weightCost Pad.box (leaves m i G) σ ≤
      256*C * ((m:ℝ)^3 / (2:ℝ)^i) * (Net.geom σ * ((2:ℝ)^i)^σ) := by
  rw [tier_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dyadic_sum hσ i) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  unfold density
  refine le_trans (mul_le_mul_of_nonneg_right (tier_size s c a (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
    (by positivity)) ?_
  exact le_of_eq (by field_simp)

end Oct
end FH.DT
#print axioms FH.DT.Oct.cost_raw

