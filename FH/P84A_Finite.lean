/-
A finite event majorant, a static witness, and the exact open unmarked mass.
-/
import FH.P84A_Meas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

theorem dim (d : ℕ) : (Fintype.card (PA.KT d) : ℝ) ≤ Real.exp (2 * (d:ℝ)^2) := by
  have e4 : (4:ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    linarith
  unfold PA.KT
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,show Fintype.card Letter = 4 from rfl,
    Nat.cast_pow,Nat.cast_ofNat]
  refine (pow_le_pow_left₀ (by norm_num) e4 (d*d)).trans_eq ?_
  rw [← Real.exp_nat_mul,Nat.cast_mul]
  ring_nf

theorem static_le (P : Params) (Φ : MPot) (u : ℕ) (i : PA.KT d) :
    er (Real.exp (price P Φ d 0 u (canonicalWord i) [])) ≤ W P Φ d u i i := by
  rw [W_eq]
  refine le_trans ?_ (ENNReal.le_tsum (0:ℕ))
  refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → FreeEvent))
  have e : Sx 0 u 0 = Set.univ := by ext; simp [Sx,StrictMono]
  have p : density P Φ d 0 u i i [] =
      er (Real.exp (price P Φ d 0 u (canonicalWord i) [])) := by
    simp [density,legal,acts,run,factor]
  simp only [lst,List.ofFn_zero,p]
  rw [e,Measure.restrict_univ,lintegral_const,volume_pi,Measure.pi_of_empty]
  simp

theorem diagonal_pos (P : Params) (Φ : MPot) (u : ℕ) (i : PA.KT d) :
    0 < W P Φ d u i i :=
  (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (static_le P Φ u i)

theorem whole_pos (P : Params) (Φ : MPot) (d u : ℕ) : 0 < O10.whole (W P Φ d) u := by
  let i : PA.KT d := fun _ => .e
  exact (diagonal_pos P Φ u i).trans_le
    ((Finset.single_le_sum (f:=W P Φ d u i) (fun _ _ => zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f:=fun k => ∑ m, W P Φ d u k m) (fun _ _ => zero_le _)
        (Finset.mem_univ i)))

theorem occ_bound (hu : 1 ≤ u) (d : ℕ) (w : Word) (l : List Timed) :
    |occ d 0 u w l| ≤ 2 * (tbox d u).vol := by
  have r := BR.occ_bounds (tbox d u) w l
  have h : (tbox d u).t1 = u := by simp [tbox,Box.t1,show 0 < u from hu]
  unfold occupation at r
  rw [h] at r
  unfold occ
  rw [Int.cast_zero,Int.cast_natCast]
  exact r

def allowance (P : Params) (d u : ℕ) : ℝ :=
  |P.τ * P.μ| * (2 * (tbox d u).vol) + (block d 0 u).card

theorem price_bound (hΦ : FHG.PotOkM ε Φ) (hu : 1 ≤ u) (P : Params)
    (d : ℕ) (w : Word) (l : List Timed) :
    price P Φ d 0 u w l ≤ allowance P d u := by
  refine add_le_add ?_ ((le_abs_self _).trans (energy_bound hΦ d 0 u ⟨w,l⟩).2)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (occ_bound hu d w l) (abs_nonneg _)

def rate (P : Params) (d : ℕ) (e : FreeEvent) :=
  if e ∈ FH.P.evs d then er P.τ else 0

theorem rate_sum (P : Params) (d : ℕ) :
    ∑' e, rate P d e ≤ er ((FH.P.evs d).card * P.τ) := by
  unfold rate
  rw [tsum_eq_sum (s:=FH.P.evs d) (fun e he => if_neg he),
    Finset.sum_congr rfl (fun e he => if_pos he),Finset.sum_const,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

theorem density_bound (hΦ : FHG.PotOkM ε Φ) (hu : 1 ≤ u) (P : Params)
    (i k : PA.KT d) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    density P Φ d 0 u i k (lst ts ev) ≤
      er (Real.exp (allowance P d u)) * ∏ q, rate P d (ev q) := by
  unfold density
  split
  next h =>
    have ok := (legal_lst d ts ev).mp h.1
    rw [mul_comm,factor_lst]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (price_bound hΦ hu P d _ _))) ?_
    have ht := P.hτ
    have nneg (e : FreeEvent) : 0 ≤ amplitude P 0 e := by
      cases e <;> simp [amplitude]
      positivity
    rw [ENNReal.ofReal_prod_of_nonneg (fun q _ => nneg (ev q))]
    refine Finset.prod_le_prod' fun q _ => ?_
    rw [rate,if_pos (FH.P.evs_mem d (ok q))]
    refine ENNReal.ofReal_le_ofReal ?_
    cases ev q <;> simp [amplitude] <;> linarith
  next => exact zero_le _

theorem fin (hΦ : FHG.PotOkM ε Φ) (P : Params) (hu : 1 ≤ u) (i k : PA.KT d) :
    W P Φ d u i k ≠ ⊤ := by
  have ht := P.hτ
  have hr : (0:ℝ) < u := by exact_mod_cast hu
  rw [W_eq]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (le_trans ?_ (exp_sum (rate P d) hr (by positivity) (rate_sum P d)
      (er (Real.exp (allowance P d u)))))
  exact ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (fun ev =>
    lintegral_mono (fun ts => density_bound hΦ hu P i k ts ev)))

theorem mass_eq (hΦ : FHG.PotOkM ε Φ) (P : Params) (d : ℕ) (hu : 1 ≤ u) :
    O10.whole (W P Φ d) u = er (Real.exp (Fu P Φ d u)) := by
  have hf := fin (d:=d) hΦ P hu
  have fm : O10.whole (W P Φ d) u ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i _ => ENNReal.sum_ne_top.mpr (fun j _ => hf i j))
  unfold Fu O10.free
  rw [O10.mass_eq hf,Real.exp_log (ENNReal.toReal_pos (whole_pos _ _ _ _).ne' fm),
    ENNReal.ofReal_toReal fm]

#print axioms dim
#print axioms static_le
#print axioms diagonal_pos
#print axioms whole_pos
#print axioms price_bound
#print axioms density_bound
#print axioms fin
#print axioms mass_eq
end FH.P84A
