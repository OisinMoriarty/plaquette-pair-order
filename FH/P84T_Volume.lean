import FH.P84T_Energy

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
open FH FH.P FH.HX.U FH.RiskT
open FHG (Fld tbox tvol)
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {d J n : ℕ} {g ε : ℝ} {y : Fld} {Φ : FHG.MPot}
  {G : FHG.Graph} {w : Word}

structure Range (P : Params) (g : ℝ) (y : Fld) (Φ : FHG.MPot) (d J : ℕ) : Prop where
  hd : 0 < d
  hj : 0 < J
  μ : |P.μ| ≤ 2
  ν : |P.ν| ≤ 6
  field : y.nm ≤ 1/4
  pot : ∃ ε ≤ 1, PotM ε Φ
  low : 0 ≤ g
  high : g ≤ 1

def upperCost (τ : ℝ) := baseCost τ + 2 + 2112 * |τ| * Real.exp 3

namespace Range
variable (h : Range P g y Φ d J)
include h

theorem weight (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    FHG.weightT P g y Φ ⟨d,J,w,G,⟨n,ts,ev⟩⟩ ≤
      er (Real.exp (baseCost P.τ * tvol d J) * (4 * |P.τ| * Real.exp 3) ^ n) := by
  obtain ⟨ε,he,hp⟩ := h.pot
  have a := (abs_le.mp (energy_bound (w:=w) (G:=G) h.hd h.hj h.μ h.ν h.field hp he ts ev)).2
  have b : ∏ i, amplitude P g (ev i) ≤ (4 * |P.τ|) ^ n := by
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod (fun i _ => abs_nonneg _) (g := fun _ => 4 * |P.τ|)
      fun i _ => amp_le h.low (h.high.trans (by norm_num)) _).trans_eq (by rw [Finset.prod_const]; simp)
  have c : FHG.skewF y ⟨n,ts,ev⟩ ≤ er (Real.exp 1 ^ n) := by
    unfold FHG.skewF
    refine (Finset.prod_le_prod' (g:=fun _ => er (Real.exp 1)) (fun i _ => ?_)).trans_eq ?_
    · apply ENNReal.ofReal_le_ofReal
      have u := (abs_le.mp (skew_err y (ev i))).2
      change 1 + y.s * FHG.skw y.hor (ev i) ≤ _
      linarith [h.field,Real.add_one_le_exp 1]
    · rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.ofReal_pow (Real.exp_pos _).le]
  unfold FHG.weightT
  split
  · refine (mul_le_mul' le_rfl c).trans ?_
    rw [← ENNReal.ofReal_mul' (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right (mul_le_mul b (Real.exp_le_exp.mpr a)
      (Real.exp_pos _).le (by positivity)) (by positivity)).trans_eq ?_
    rw [mul_pow _ (Real.exp 3),← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_add,
      show (n:ℝ)*3 = 2*n + n*1 by ring,Real.exp_add]
    ring
  · exact zero_le _

/-- Sum over the full torus alphabet. Uses the factorial bound from HX_UL.JJ_up. -/
theorem sum_bound (G : FHG.Graph) (f : FHG.THist → ℝ≥0∞) (hf : ∀ h, f h ≤ 1) :
    ∑ w : W0 d, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
      ∫⁻ ts in simplex (tbox d J) n, FHG.weightT P g y Φ ⟨d,J,FHG.perW w,G,⟨n,ts,ev⟩⟩ *
        f ⟨d,J,FHG.perW w,G,⟨n,ts,ev⟩⟩ ≤ er (Real.exp (upperCost P.τ * tvol d J)) := by
  let W (w : W0 d) (n : ℕ) (ev : Fin n → FreeEvent) (ts : Fin n → ℝ) :=
    FHG.weightT P g y Φ ⟨d,J,FHG.perW w,G,⟨n,ts,ev⟩⟩ * f ⟨d,J,FHG.perW w,G,⟨n,ts,ev⟩⟩
  let B := baseCost P.τ * tvol d J
  let a : ℝ := 3
  have hJ := h.hj
  have hd := h.hd
  set A : ℝ := 4 * |P.τ| * Real.exp a with hA
  have A0 : 0 ≤ A := by positivity
  set l := (FHG.tbox d J).len with hl
  have l0 : 0 < l := (FHG.tbox d J).hlen
  have lJ : l = J := by rw [hl]; unfold FHG.tbox Box.len; simp [hJ]
  have b1 : ∀ (w : W0 d) (n : ℕ) (ev : Fin n → FreeEvent), ∫⁻ ts in simplex (FHG.tbox d J) n, W w n ev ts ≤ er (Real.exp B * A ^ n) * er (l ^ n / n.factorial) := fun w n ev => by
    refine (lintegral_mono fun ts => (?_ : _ ≤ er (Real.exp B * A ^ n))).trans ?_
    · exact (mul_le_of_le_one_right' (hf _)).trans (h.weight ts ev)
    · rw [setLIntegral_const]; exact mul_le_mul_left' (FH.DR.simplex_vol _ n) _
  have b2 : ∀ (w : W0 d) (n : ℕ), ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (FHG.tbox d J) n, W w n ev ts ≤ er (Real.exp B * (((evs d).card * A * l) ^ n / n.factorial)) := fun w n => by
    rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin n => evs d) fun ev hev => ?_]
    · refine (Finset.sum_le_sum fun ev _ => b1 w n ev).trans ?_
      rw [Finset.sum_const, Fintype.card_piFinset_const, nsmul_eq_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast; rw [mul_pow, mul_pow]; ring
    · have : ¬ ∀ i, FHG.okT d (ev i) := fun h => hev (Fintype.mem_piFinset.mpr fun i => evs_mem d (h i))
      refine (lintegral_congr fun ts => ?_).trans lintegral_zero
      unfold W FHG.weightT; rw [if_neg fun h => this h.1,zero_mul]
  have b3 : ∀ w : W0 d, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (FHG.tbox d J) n, W w n ev ts ≤ er (Real.exp B * Real.exp ((evs d).card * A * l)) := fun w => by
    refine (ENNReal.tsum_le_tsum (b2 w)).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) ((Real.summable_pow_div_factorial _).mul_left _), tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine (Finset.sum_le_sum fun w _ => b3 w).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, card_let, Fintype.card_prod, Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have four : ((4 ^ (d * d) : ℕ) : ℝ) ≤ Real.exp (2 * (d : ℝ) ^ 2) := by
    have e2 : (4:ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1:ℝ); rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    calc ((4 ^ (d * d) : ℕ) : ℝ) = 4 ^ (d * d) := by push_cast; rfl
      _ ≤ Real.exp 2 ^ (d * d) := pow_le_pow_left₀ (by norm_num) e2 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ee : ((evs d).card : ℝ) * A * l ≤ 2112 * |P.τ| * Real.exp a * ((d : ℝ) ^ 2 * J) := by
    rw [lJ]
    calc ((evs d).card : ℝ) * A * J ≤ 528 * (d : ℝ) ^ 2 * A * J := by gcongr; exact evs_c hd
      _ = _ := by rw [hA]; ring
  calc ((4 ^ (d * d) : ℕ) : ℝ) * (Real.exp B * Real.exp ((evs d).card * A * l)) ≤ Real.exp (2 * (d : ℝ) ^ 2) * (Real.exp B * Real.exp (2112 * |P.τ| * Real.exp a * ((d : ℝ) ^ 2 * J))) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have q : (d:ℝ)^2 ≤ (d:ℝ)^2 * J := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hJ)
      unfold B upperCost tvol a
      linarith

theorem upper (hg : FHG.GraphOkT d J G) (f : FHG.THist → ℝ≥0∞) (hf : ∀ h, f h ≤ 1) :
    FHG.ZT P g y Φ d J G f ≤ er (Real.exp (G.E + upperCost P.τ * tvol d J)) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (h.sum_bound G f hf)
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ h.low h.high)).trans
    (Real.exp_le_exp.mpr (abs_le.mp (edge_bound hg h.field)).2)

theorem lower :
    er (Real.exp (-(baseCost P.τ * tvol d J))) ≤ FHG.Zper P g y Φ d J := by
  obtain ⟨ε,he,hp⟩ := h.pot
  unfold FHG.Zper FHG.ZT
  have z : er (g ^ (Finset.univ.filter fun v => (FHG.Graph.empty.node v).src ≠ 0).card *
      Real.exp (FHG.edgeXT .empty y.vec)) = 1 := by simp [FHG.edgeXT,FHG.Graph.empty]
  rw [FHG.er,z,one_mul]
  let w0 : W0 d := fun _ => Letter.e
  refine le_trans ?_ (Finset.single_le_sum (f := fun w : W0 d => ∑' n : ℕ,
    ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (tbox d J) n,
      FHG.weightT P g y Φ (TH d J (FHG.perW w) ts ev) * 1) (fun _ _ => zero_le _) (Finset.mem_univ w0))
  refine le_trans ?_ (ENNReal.le_tsum 0)
  refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → FreeEvent))
  have v : volume (simplex (tbox d J) 0) = 1 := by
    have : simplex (tbox d J) 0 = Set.univ := Set.eq_univ_of_forall fun ts => ⟨fun i => i.elim0, fun i => i.elim0⟩
    rw [this,volume_pi,Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → ℝ),Measure.dirac_apply_of_mem (Set.mem_univ _)]
  refine le_trans (le_of_eq (show _ = ∫⁻ _ts in simplex (tbox d J) 0,
    er (Real.exp (-(baseCost P.τ * tvol d J))) by rw [setLIntegral_const,v,mul_one])) ?_
  refine lintegral_mono fun ts => ?_
  have ac : (TH d J (FHG.perW w0) ts (Fin.elim0 : Fin 0 → FreeEvent)).acts = [] := by
    unfold FHG.THist.acts FHG.THist.nodes TH; simp [chron,FHG.Graph.empty]
  unfold FHG.weightT
  rw [mul_one,if_pos ⟨fun i => i.elim0,FHG.perW w0,by rw [ac];rfl,fun x _ => rfl⟩]
  have a := (abs_le.mp (energy_bound (w:=FHG.perW w0) (G:=.empty)
    h.hd h.hj h.μ h.ν h.field hp he ts Fin.elim0)).1
  simp only [Nat.cast_zero,mul_zero,add_zero] at a
  simp only [TH,FHG.skewF,Fin.prod_univ_zero,one_mul,mul_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr a)

#print axioms weight
#print axioms sum_bound
#print axioms upper
#print axioms lower
end Range
end P84T
