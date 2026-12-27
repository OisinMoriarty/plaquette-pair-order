/-
Bound the open prefixed potential by adding the increment estimates through each
ordinary cell. Only supports inside the box enter, giving a finite sum.
-/
import FH.Plus_Torus
import FH.P_MeasG
open MeasureTheory
noncomputable section
namespace FH.R6.CN
open FH.C FH.P Classical

theorem inside_tb {Q : Box} {X : Finset Cell} (h : Q.inside X) : X ⊆ Tb Q := by
  intro z hz
  obtain ⟨a,b⟩ := h z hz
  have b' := b (show (z.2 : ℝ) ∈ cellTime z.2 from ⟨le_rfl, by linarith⟩)
  exact Tb_mem a (by linarith [b'.1]) b'.2

theorem tb_card {Q : Box} (hcube : Q.IsCube) (hs : 128 ≤ Q.s) :
    ((Tb Q).card : ℝ) ≤ 20 * Q.s ^ 3 := by
  obtain ⟨h₁,h₂⟩ := cube_width hcube hs
  have h : ((Finset.Icc (⌊Q.t0⌋ - 1) ⌈Q.t1⌉).card : ℝ) ≤ 5 * Q.s := by
    rw [Int.card_Icc]
    rcases le_total 0 (⌈Q.t1⌉ + 1 - (⌊Q.t0⌋ - 1)) with h|h
    · have e : (((⌈Q.t1⌉ + 1 - (⌊Q.t0⌋ - 1)).toNat : ℕ) : ℝ) =
          ((⌈Q.t1⌉ + 1 - (⌊Q.t0⌋ - 1) : ℤ) : ℝ) := by
        have := Int.toNat_of_nonneg h
        exact_mod_cast this
      rw [e]
      push_cast
      have he : Q.t1 = Q.t0 + Q.s := by rw [Box.t1,hcube.2.2.2]
      linarith [Int.ceil_lt_add_one Q.t1,Int.lt_floor_add_one Q.t0]
    · rw [Int.toNat_of_nonpos h]
      push_cast
      linarith
  have e : (Q.sites.card : ℝ) = Q.L1 * Q.L2 := by simp [Box.sites]
  rw [Tb, Finset.card_product, Nat.cast_mul,e]
  calc _ ≤ (2 * Q.s) * (2 * Q.s) * (5 * Q.s) := by gcongr
    _ = _ := by ring

/-- Constant controlling the price of converting a torus increment to ordinary cells. -/
def charge (c : Cst) : ℝ := 4 * (211 * c.ϱ) ^ 12

def Steps (c : Cst) (R₀ : ℝ) (Φ : ℕ → FHG.MPot) (k : ℕ) : Prop :=
  ∀ i < k, ∀ ω z (T : Finset (Finset Cell)), (∀ X ∈ T, z ∈ X) →
    ∑ X ∈ T, |Φ (i+1) X ω [] - Φ i X ω []| ≤
      charge c * (xj c R₀ i * c.Rj R₀ i ^ 12)

variable {c : Cst} {R₀ : ℝ} {Φ : ℕ → FHG.MPot} {k : ℕ}
theorem through_cell (hc : c.Ok) (h1 : 1 ≤ R₀) (hs : 80 * charge c * c.C4 ≤ R₀)
    (hzero : ∀ X ω, Φ 0 X ω [] = 0) (hstep : Steps c R₀ Φ k)
    (ω : History) (z : Cell) (T : Finset (Finset Cell)) (ht : ∀ X ∈ T, z ∈ X) :
    ∑ X ∈ T, |Φ k X ω []| ≤ 1 / 40 := by
  have aux : ∑ X ∈ T, |Φ k X ω []| ≤
      charge c * ∑ i ∈ Finset.range k, xj c R₀ i * c.Rj R₀ i ^ 12 := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      rw [Finset.sum_range_succ,mul_add]
      have ho := ih (fun i hi => hstep i (by omega))
      have hn := hstep k k.lt_succ_self ω z T ht
      refine le_trans ?_ (add_le_add ho hn)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun X _ => ?_
      exact le_trans (le_of_eq (by congr 1; ring : |Φ (k+1) X ω []| =
        |Φ k X ω [] + (Φ (k+1) X ω [] - Φ k X ω [])|)) (abs_add_le _ _)
  have hc0 : 0 ≤ charge c := by unfold charge; positivity
  have hpos : 0 < R₀ := by linarith
  refine aux.trans ((mul_le_mul_of_nonneg_left (Tj12_le hc h1 k) hc0).trans ?_)
  field_simp
  linarith

theorem open_small (hc : c.Ok) (h1 : 1 ≤ R₀) (hsm : 80 * charge c * c.C4 ≤ R₀)
    (hzero : ∀ X ω, Φ 0 X ω [] = 0) (hemp : ∀ ω, Φ k ∅ ω [] = 0)
    (hstep : Steps c R₀ Φ k) {Q : Box} (hcube : Q.IsCube) (hs : 128 ≤ Q.s)
    (ω : History) : FHG.PhiOnM (Φ k) Q .open_ [] ω ≤ Q.s ^ 3 / 2 := by
  change (∑' X, if Q.inside X then Φ k X ω [] else 0) ≤ _
  rw [tsum_eq_sum (s:=(Tb Q).powerset)]
  swap
  · intro X hX
    exact if_neg (fun hi => hX (Finset.mem_powerset.mpr (inside_tb hi)))
  calc
    _ ≤ ∑ X ∈ (Tb Q).powerset, ∑ z ∈ Tb Q, if z ∈ X then |Φ k X ω []| else 0 := by
      refine Finset.sum_le_sum fun X hX => ?_
      by_cases hx : X.Nonempty
      · obtain ⟨z,hz⟩ := hx
        refine le_trans ?_ (Finset.single_le_sum (f:=fun z => if z ∈ X then |Φ k X ω []| else 0)
          (fun z _ => by dsimp only; split_ifs <;> positivity) (Finset.mem_powerset.mp hX hz))
        dsimp only
        rw [if_pos hz]
        split_ifs
        · exact le_abs_self _
        · exact abs_nonneg _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hx]
        simp [hemp]
    _ = ∑ z ∈ Tb Q, ∑ X ∈ (Tb Q).powerset, if z ∈ X then |Φ k X ω []| else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _z ∈ Tb Q, (1/40:ℝ) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.sum_filter]
      exact through_cell hc h1 hsm hzero hstep ω z _ (fun X hX => (Finset.mem_filter.mp hX).2)
    _ ≤ Q.s ^ 3 / 2 := by
      rw [Finset.sum_const,nsmul_eq_mul]
      linarith [tb_card hcube hs]

end FH.R6.CN
#print axioms FH.R6.CN.open_small

