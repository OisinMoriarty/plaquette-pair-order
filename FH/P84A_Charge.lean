/-
A common weighted support estimate for the open energies and the seam errors.
-/
import FH.P84A_Slab
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

structure Envelope (Φ : MPot) (β : Finset Cell → ℝ) : Prop where
  major : ∀ X h m, |Φ X h m| ≤ β X
  norm : ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) →
    ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ 1

theorem envelope (h : FHG.PotOkM ε Φ) : ∃ β, Envelope Φ β := by
  obtain ⟨β, b, c⟩ := h.norm
  exact ⟨β, b, fun z S p => (c z S p).trans h.small⟩

variable {β : Finset Cell → ℝ} {C : ℝ} {f : Finset Cell → ℝ}

theorem Envelope.nn (b : Envelope Φ β) (X : Finset Cell) : 0 ≤ β X :=
  (abs_nonneg _).trans (b.major X ⟨fun _ => .e,[]⟩ [])

theorem Envelope.scale (b : Envelope Φ β) (X : Finset Cell) :
    β X ≤ (1 + (cdiam X : ℝ))^6 * β X :=
  le_mul_of_one_le_left (b.nn X) (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem Envelope.charge (b : Envelope Φ β) (T : Finset Cell) (hC : 0 ≤ C)
    (hit : ∀ X, f X ≠ 0 → ∃ z ∈ T, z ∈ X ∧ |f X| ≤ C * ((1 + (cdiam X : ℝ))^6 * β X)) :
    Summable f ∧ |∑' X, f X| ≤ C * T.card := by
  let g (X : Finset Cell) := (1 + (cdiam X : ℝ))^6 * β X
  have nn (X : Finset Cell) : 0 ≤ g X := (b.nn X).trans (b.scale X)
  have s (S : Finset (Finset Cell)) : ∑ X ∈ S, |f X| ≤ C * T.card := by
    have n (X : Finset Cell) (z : Cell) : 0 ≤ if z ∈ X then g X else 0 := by
      split_ifs <;> first | exact nn _ | exact le_rfl
    calc
      _ ≤ ∑ X ∈ S, C * ∑ z ∈ T, if z ∈ X then g X else 0 := by
        refine Finset.sum_le_sum fun X _ => ?_
        by_cases h0 : f X = 0
        · rw [h0,abs_zero]
          exact mul_nonneg hC (Finset.sum_nonneg fun x _ => n _ _)
        obtain ⟨z,hz,hx,h⟩ := hit X h0
        have k := Finset.single_le_sum (f:=fun z => if z ∈ X then g X else 0)
          (fun z _ => n X z) hz
        beta_reduce at k
        rw [if_pos hx] at k
        exact h.trans (mul_le_mul_of_nonneg_left k hC)
      _ ≤ C * T.card := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [show (T.card:ℝ) = ∑ _ ∈ T, (1:ℝ) by simp]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← Finset.sum_filter]
        exact b.norm _ _ (fun X hX => (Finset.mem_filter.1 hX).2)
  have sm := summable_of_sum_le (fun X => abs_nonneg (f X)) s
  exact ⟨sm.of_abs, (norm_tsum_le_tsum_norm (f:=f) sm).trans (sm.tsum_le_of_sum_le s)⟩

theorem share_nn (d : ℕ) (X : Finset Cell) : 0 ≤ share d X := by unfold share; positivity

theorem share_le (d : ℕ) (X : Finset Cell) : share d X ≤ 1 := by
  rcases X.eq_empty_or_nonempty with rfl|h
  · simp [share]
  unfold share
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)

theorem share_hit (m : share d X ≠ 0) : ∃ z ∈ X, z.1 ∈ sites d := by
  by_contra h
  have e : (X.filter fun z => z.1 ∈ sites d) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun z hz p => h ⟨z,hz,p⟩
  exact m (by simp [share,e])

theorem contribution_info {h : History} (p : contribution Φ d a b h X ≠ 0) :
    contained d a b X ∧ share d X ≠ 0 ∧ Φ X (localH d X h) [] ≠ 0 := by
  have hc : contained d a b X := by by_contra n; exact p (if_neg n)
  rw [contribution,if_pos hc] at p
  exact ⟨hc,left_ne_zero_of_mul p,right_ne_zero_of_mul p⟩

theorem Envelope.cost (r : Envelope Φ β) (h : History) :
    |contribution Φ d a b h X| ≤ β X := by
  unfold contribution
  split
  · rw [abs_mul,abs_of_nonneg (share_nn d X)]
    exact (mul_le_mul (share_le d X) (r.major X _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [abs_zero]
    exact r.nn X

def block (d : ℕ) (a b : ℤ) := sites d ×ˢ Finset.Ico a b

theorem energy_bound (hΦ : FHG.PotOkM ε Φ) (d : ℕ) (a b : ℤ) (h : History) :
    Summable (contribution Φ d a b h) ∧ |energy Φ d a b h| ≤ (block d a b).card := by
  obtain ⟨β,r⟩ := envelope hΦ
  suffices h' : Summable (contribution Φ d a b h) ∧
      |energy Φ d a b h| ≤ 1 * (block d a b).card by simpa using h'
  refine r.charge _ zero_le_one (fun X hx => ?_)
  obtain ⟨hc,p,-⟩ := contribution_info hx
  obtain ⟨z,hz,hs⟩ := share_hit p
  refine ⟨z,Finset.mem_product.2 ⟨hs,Finset.mem_Ico.2 (hc.2.2 z hz)⟩,hz,?_⟩
  rw [one_mul]
  exact (r.cost _).trans (r.scale _)

theorem sites_card (d : ℕ) : (sites d).card = d^2 := by
  simp [sites,tbox,Box.sites,pow_two]

theorem block_card (d : ℕ) (a b : ℤ) :
    (block d a b).card = d^2 * (b-a).toNat := by
  rw [block,Finset.card_product,sites_card,Int.card_Ico]

#print axioms Envelope.charge
#print axioms energy_bound
#print axioms block_card
end FH.P84A
