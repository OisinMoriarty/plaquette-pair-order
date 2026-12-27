/-
Full cells between half-integer faces and the cost of the two one-half-unit extensions.
-/
import FH.P84A_Step1
import FH.DT_Occ
import FH.HX_UL
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

def half (j : ℤ) : ℝ := j + 1/2

theorem full_cells (j k s : ℤ) :
    (half j ≤ (s:ℝ) ∧ (s:ℝ)+1 ≤ half k) ↔ j+1 ≤ s ∧ s < k := by
  unfold half
  constructor
  · rintro ⟨a,b⟩
    have p : (j:ℝ) < s := by linarith
    have q : (s:ℝ) < k := by linarith
    exact ⟨by have := Int.cast_lt.mp p; omega,Int.cast_lt.mp q⟩
  · rintro ⟨a,b⟩
    have p : (j:ℝ)+1 ≤ s := by exact_mod_cast a
    have q : (s:ℝ)+1 ≤ k := by exact_mod_cast (show s+1 ≤ k by omega)
    constructor <;> linarith

theorem pad_energy (hΦ : FHG.PotOkM ε Φ) (d : ℕ) (a b : ℤ) (h : History) :
    |energy Φ d a (b+1) h - energy Φ d (a+1) b h| ≤ 18*(d:ℝ)^2 := by
  obtain ⟨β,r⟩ := envelope hΦ
  let f (X : Finset Cell) := contribution Φ d a (b+1) h X - contribution Φ d (a+1) b h X
  have m := r.charge (f:=f) (plane d a ∪ plane d b) zero_le_one (by
    intro X hx
    have n : ¬ contained d (a+1) b X := by
      intro g
      have a' : contained d a (b+1) X := ⟨g.1,g.2.1,fun z hz => by have := g.2.2 z hz; omega⟩
      exact hx (by simp [f,contribution,if_pos g,if_pos a'])
    have e : f X = contribution Φ d a (b+1) h X := by
      unfold f
      rw [show contribution Φ d (a+1) b h X = 0 from if_neg n,sub_zero]
    rw [e] at hx ⊢
    obtain ⟨g,p,_⟩ := contribution_info hx
    obtain ⟨z,hz,y⟩ : ∃ z ∈ X, z.2 = a ∨ z.2 = b := by
      by_contra! r'
      exact n ⟨g.1,g.2.1,fun z hz => by have := g.2.2 z hz; have := r' z hz; omega⟩
    refine ⟨z,?_,hz,by rw [one_mul]; exact (r.cost h).trans (r.scale X)⟩
    have k := in_band p g.2.1 hz
    exact Finset.mem_union.mpr (y.imp (fun t => Finset.mem_product.mpr ⟨k,Finset.mem_singleton.mpr t⟩)
      (fun t => Finset.mem_product.mpr ⟨k,Finset.mem_singleton.mpr t⟩)))
  unfold energy
  rw [← (energy_bound hΦ d a (b+1) h).1.tsum_sub (energy_bound hΦ d (a+1) b h).1]
  refine m.2.trans ?_
  rw [one_mul]
  have k := Finset.card_union_le (plane d a) (plane d b)
  rw [plane_card,plane_card] at k
  exact (Nat.cast_le.mpr k).trans_eq (by push_cast; ring)

def occH (d : ℕ) (a b : ℤ) (w : Word) (l : List Timed) : ℝ :=
  ∫ t in half a..half b, (count (sites d) (wordAt w l t) : ℝ)

theorem pad_occ (d : ℕ) (a b : ℤ) (w : Word) (l : List Timed) :
    |occ d a (b+1) w l - occH d a b w l| ≤ 2*(d:ℝ)^2 := by
  let f (t : ℝ) := (count (sites d) (wordAt w l t) : ℝ)
  have mid (t u : ℝ) (p : u-t = 1/2) : |∫ x in t..u, f x| ≤ (d:ℝ)^2 := by
    have h : ∀ x ∈ Set.uIoc t u, ‖f x‖ ≤ 2 * ((sites d).card : ℝ) := by
      intro x _
      have g := count_rng (sites d) (wordAt w l x)
      rw [Real.norm_eq_abs,abs_of_nonneg g.1]
      exact g.2
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq ?_
    rw [p,abs_of_nonneg (by norm_num),sites_card,Nat.cast_pow]
    ring
  have r := mid a (half a) (by unfold half; ring)
  have s := mid (half b) ((b+1:ℤ):ℝ) (by unfold half; push_cast; ring)
  have e : occ d a (b+1) w l - occH d a b w l =
      (∫ t in (a:ℝ)..half a, f t) + (∫ t in half b..((b+1:ℤ):ℝ), f t) := by
    unfold occ occH
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (cnt_ii w l (sites d) a (half a)) (cnt_ii _ _ _ _ _),
        ← intervalIntegral.integral_add_adjacent_intervals
          (cnt_ii w l (sites d) (half a) (half b)) (cnt_ii _ _ _ _ _)]
    unfold f
    ring
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add r s).trans_eq (two_mul _).symm)

def priceH (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (w : Word) (l : List Timed) : ℝ :=
  P.τ * P.μ * occH d a b w l + energy Φ d (a+1) b ⟨w,l⟩

theorem pad_price (hΦ : FHG.PotOkM ε Φ) (P : Params) (d : ℕ) (a b : ℤ) (w : Word) (l : List Timed) :
    |price P Φ d a (b+1) w l - priceH P Φ d a b w l| ≤ (18+2*|P.τ*P.μ|)*(d:ℝ)^2 := by
  unfold price priceH
  rw [add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (pad_occ d a b w l) (abs_nonneg _))
    (pad_energy hΦ d a b ⟨w,l⟩)).trans_eq (by ring)


#print axioms full_cells
#print axioms pad_energy
#print axioms pad_occ
#print axioms pad_price
end FH.P84A
