/-
  The six outer layers have vanishing volume. Take K.lam with exponent
  one so that its exceptional cost is exactly volume.
-/
import FH.SH_VLocal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


open FH.K
variable {q : V → ℝ} {c C M A B τ η : ℝ}
def boundary (n : ℕ) : Finset Cu :=
  Finset.univ.biUnion fun i : Fin 3 => mt n (E3 i) 0 ∪ mt n (E3 i) (1 - (2^n)⁻¹)

theorem boundary_size (n : ℕ) : ((boundary n).card:ℝ) * K.cs 1 n ≤ 54 * rr 1 n := by
  have h1 : (boundary n).card ≤ ∑ i : Fin 3, ((mt n (E3 i) 0).card +
      (mt n (E3 i) (1-(2^n)⁻¹)).card) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_union_le _ _)
  have h2 : (boundary n).card ≤ 54 * 4^n := by
    have e := fun (i : Fin 3) a => mt_card (E3_le i) ⟨i,by simp [E3];norm_num⟩ n a
    refine h1.trans ((Finset.sum_le_sum fun i _ => add_le_add (e i _) (e i _)).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  rw [← cs_eq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (cs_nn _ _)

theorem interior {n : ℕ} {p : Cu} (hp : p ∈ lev n) (h : p ∉ boundary n) : nb p := by
  obtain ⟨pj,pv⟩ := mem_lev.1 hp
  have h1 : ∀ i, p ∉ mt n (E3 i) 0 := fun i v => h
    (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,Finset.mem_union_left _ v⟩)
  have h2 : ∀ i, p ∉ mt n (E3 i) (1-(2^n)⁻¹) := fun i v => h
    (Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,Finset.mem_union_right _ v⟩)
  refine ⟨pv, fun i => ⟨fun e => not_mt ⟨pj,pv⟩ (h1 i) (corner_mem p) ?_,
    fun e => not_mt ⟨pj,pv⟩ (h2 i) (corner_mem p) ?_⟩⟩
  · rw [dot_E3];unfold corner;rw [e];simp
  · rw [dot_E3];unfold corner
    have := two_pos' n
    rw [e,pj,Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    field_simp

theorem rooms (h : FHE.E1 q c C) (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ N ≥ n, ∃ e : Cx n → ℝ, (∑ k, e k) ≤ η ∧
      ∀ k, 0 ≤ e k ∧ Room c C M (e k) (block k) N := by
  have hl := (rr_tend one_pos).const_mul 54
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_le_const (show 0 < η / 2 by positivity)] with n hn
  set δ := η / 2 / 8^n with hd
  have hd0 : 0 < δ := by positivity
  obtain ⟨N,hN,H⟩ := K.lam one_pos 3 n δ hd0
  let e : Cu → ℝ := fun p => (if p ∈ boundary n then K.cs 1 n else 0)+δ
  have hr : 0 ≤ span c C M := by
    have hm := zero_le_one.trans (radius_ge h hM)
    unfold span
    positivity
  refine ⟨N,hN,fun k => e (block k),?_,fun k => ?_⟩
  · rw [← block_sum e]
    have h1 : ∑ p ∈ lev n, e p ≤ (boundary n).card * K.cs 1 n + 8^n*δ := by
      simp only [e]
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      refine add_le_add (sum_ite_card _ _ (cs_nn _ _)) (mul_le_mul_of_nonneg_right ?_ hd0.le)
      exact_mod_cast card_lev n
    have h2 : 8^n*δ = η/2 := by rw [hd];field_simp
    linarith only [h1,h2,hn,boundary_size n]
  have he : δ ≤ e (block k) := le_add_of_nonneg_left (by split_ifs;exact cs_nn _ _; exact le_rfl)
  refine ⟨hd0.le.trans he, fun W hw v hv => ?_⟩
  by_cases hk : block k ∈ boundary n
  · refine Sol.exc hr hN (block_vd k) ?_
    simp only [e,if_pos hk]
    exact le_add_of_nonneg_right hd0.le
  · exact (H _ rfl (interior (block_mem k) hk) W _ hw v hv).mono le_rfl le_rfl he

#print axioms rooms
end FH.QG.SH.VF
