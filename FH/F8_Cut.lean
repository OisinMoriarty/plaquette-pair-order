/-
F.4 for a single field. The product cut keeps the actual area of
each family of seams, including on boxes of unbounded aspect ratio.
-/
import FH.HX_WZ
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal

def cost (Q : Box) (a b c : ℝ) := a * Q.L2 * Q.len + Q.L1 * b * Q.len + Q.L1 * Q.L2 * c
def seam (τ : ℝ) := 3 * (16 + 2112 * τ)

variable {α β γ : Type} {J1 : Finset α} {J2 : Finset β} {J3 : Finset γ} {lo1 : α → ℤ} {l1 : α → ℕ} {lo2 : β → ℤ} {l2 : β → ℕ} {lo3 l3 : γ → ℝ} {S : Set ℝ} {Q : Box} {B : α × β × γ → Box}
variable (h1 : AxZ J1 lo1 l1 Q.x1 Q.L1) (h2 : AxZ J2 lo2 l2 Q.x2 Q.L2) (h3 : AxR J3 lo3 l3 Q.t0 Q.len S) (hB : IsP B J1 J2 J3 lo1 l1 lo2 l2 lo3 l3)

include h1 h2 h3 hB
theorem bd_sum8  : ((∑ i ∈ J1 ×ˢ (J2 ×ˢ J3), (bdC (B i)).card : ℕ) : ℝ) ≤ 6 * (cost Q J1.card J2.card J3.card) := by
  have l0 : 0 ≤ Q.len := Q.hlen.le
  have c1 : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ Q.L2 := Nat.cast_nonneg _
  have e : ∀ i ∈ J1 ×ˢ (J2 ×ˢ J3), ((bdC (B i)).card : ℝ) ≤ 6 * ((l1 i.1 : ℝ) * (l2 i.2.1 : ℝ) * 1 + (l1 i.1 : ℝ) * 1 * l3 i.2.2 + 1 * (l2 i.2.1 : ℝ) * l3 i.2.2) := fun i hi => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hB _ hi
    refine (bdC_card (by rw [a6]; exact h3.one _ (Finset.mem_product.1 (Finset.mem_product.1 hi).2).2)).trans (le_of_eq ?_)
    unfold FH.B.bArea; rw [a2, a4, a6]; ring
  push_cast
  refine (Finset.sum_le_sum e).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, sum3' J1 J2 J3 (fun r => (l1 r : ℝ)) (fun r => (l2 r : ℝ)) fun _ => 1, sum3' J1 J2 J3 (fun r => (l1 r : ℝ)) (fun _ => 1) l3,
    sum3' J1 J2 J3 (fun _ => 1) (fun r => (l2 r : ℝ)) l3, h3.sum, ← Nat.cast_sum, ← Nat.cast_sum, h1.sum, h2.sum]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold cost; linarith
omit h1 h2 h3 hB in
theorem ev_sum8 [DecidableEq α] [DecidableEq β]  :
    ((evs (Csite J1 J2 lo1 l1 lo2 l2 Q)).card : ℝ) * (Q.t1 - Q.t0) ≤ 528 * (cost Q J1.card J2.card J3.card) := by
  have l0 : 0 ≤ Q.len := Q.hlen.le
  have c1 : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ Q.L2 := Nat.cast_nonneg _
  rw [show Q.t1 - Q.t0 = Q.len by unfold Box.t1; ring]
  have a : ((evs (Csite J1 J2 lo1 l1 lo2 l2 Q)).card : ℝ) ≤ 528 * (J1.card * Q.L2 + J2.card * Q.L1) := by
    have n : (evs (Csite J1 J2 lo1 l1 lo2 l2 Q)).card ≤ 528 * (J1.card * Q.L2 + J2.card * Q.L1) := le_trans (evs_card _) (Nat.mul_le_mul_left 528 Csite_card)
    have n' := (Nat.cast_le (α := ℝ)).2 n
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using n'
  refine (mul_le_mul_of_nonneg_right a l0).trans ?_
  unfold cost; linarith [show 0 ≤ (Q.L1:ℝ)*Q.L2*J3.card by positivity]
theorem wd_sum8  : ((∑ i ∈ J1 ×ˢ (J2 ×ˢ J3), (B i).sites.card : ℕ) : ℝ) ≤ cost Q J1.card J2.card J3.card := by
  have c1 : (0 : ℝ) ≤ Q.L1 := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ Q.L2 := Nat.cast_nonneg _
  have e : ∀ i ∈ J1 ×ˢ (J2 ×ˢ J3), ((B i).sites.card : ℝ) = (l1 i.1 : ℝ) * (l2 i.2.1 : ℝ) * 1 := fun i hi => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hB _ hi
    simp [Box.sites, a2, a4]
  push_cast
  rw [Finset.sum_congr rfl e, sum3' J1 J2 J3 (fun r => (l1 r : ℝ)) (fun r => (l2 r : ℝ)) fun _ => 1, ← Nat.cast_sum, ← Nat.cast_sum, h1.sum, h2.sum]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have l0 := Q.hlen
  unfold cost; linarith [show 0 ≤ (J1.card:ℝ)*Q.L2*Q.len by positivity, show 0 ≤ (Q.L1:ℝ)*J2.card*Q.len by positivity]

omit h1 h2 h3 hB in
theorem cost_le (Q : Box) {a b c u : ℝ} (p : 0 < u) (ha : a * u ≤ Q.L1) (hb : b * u ≤ Q.L2)
    (hc : c * u ≤ Q.len) : cost Q a b c ≤ 3 * (Q.vol/u) := by
  have l0 := Q.hlen
  unfold cost Box.vol
  rw [← mul_div_assoc,le_div_iff₀ p]
  linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ (Q.L2:ℝ)*Q.len by positivity),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ (Q.L1:ℝ)*Q.len by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ (Q.L1:ℝ)*Q.L2 by positivity)]

theorem vol_eq : ∑ i ∈ J1 ×ˢ (J2 ×ˢ J3), (B i).vol = Q.vol := by
  calc _ = ∑ i ∈ J1 ×ˢ (J2 ×ˢ J3), (l1 i.1:ℝ) * l2 i.2.1 * l3 i.2.2 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            obtain ⟨_,a,_,b,_,c⟩ := hB i hi
            unfold Box.vol; rw [a,b,c]
    _ = _ := by
      rw [sum3' J1 J2 J3 (fun r => (l1 r:ℝ)) (fun r => (l2 r:ℝ)) l3, ← Nat.cast_sum, ← Nat.cast_sum, h1.sum,h2.sum,h3.sum]
      rfl

theorem cut_prod8
    (hne : (J1 ×ˢ (J2 ×ˢ J3)).Nonempty) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hb : FHG.n3 b ≤ 1) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM}
    {lam : Record} (hU : FHG.Unrestr Q lam) (he : FHGR.U.ExtOk e Q lam)  :
    FHG.Zo P g b Φ e Q lam ≤ er (Real.exp ((16 + 2112 * P.τ) * (cost Q J1.card J2.card J3.card))) * ∏ i ∈ J1 ×ˢ (J2 ×ˢ J3), SS P g b Φ (B i) := by
  classical
  refine (cut_dv (prod_dv h1 h2 h3 hB) hne g0 g1 hb hΦ hU he (Csite_ok h1 h2 h3 hB)).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
  have hτ := P.hτ
  have n1 := bd_sum8 h1 h2 h3 hB
  have n2 := ev_sum8 (Q := Q) (J1 := J1) (J2 := J2) (J3 := J3) (lo1 := lo1) (l1 := l1) (lo2 := lo2) (l2 := l2)
  have n3 := wd_sum8 h1 h2 h3 hB
  have m1 := (mul_le_of_le_one_right (Nat.cast_nonneg _) hΦ.small).trans n1
  have m2 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ 2 * P.τ by positivity)
  rw [← mul_assoc] at m2
  linarith
end FH.F8
#print axioms FH.F8.cut_prod8
#print axioms FH.F8.vol_eq
