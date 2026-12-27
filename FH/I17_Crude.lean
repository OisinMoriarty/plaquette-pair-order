/- The cost of all free events at reduced activity is exponentially small in the penalty. -/
import FH.I17_Damp
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {P : Params} {p M V : ℝ} {y : Ev} {ℓ : List Ev}

def cycle (P : Params) (V : ℝ) := 2 * P.τ * |P.μ| + 3 * P.ε₀ + V

def lowRate (P : Params) (Q : Box) (M : ℝ) (e : FreeEvent) : ℝ≥0∞ :=
  er (Real.exp (-M)) * eventCap P Q e

theorem low_sum (P : Params) (Q : Box) (M : ℝ) :
    ∑' e, lowRate P Q M e ≤ er (Real.exp (-M) * (4224 * P.τ * Q.sites.card)) := by
  unfold lowRate
  rw [ENNReal.tsum_mul_left,ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_left' (event_sum P Q) _

theorem low_cap (hb : n3 b ≤ 1) (hA : region Q ⊆ A) (hy : y.2.ok Q.sites)
    (ht : Q.t0 < y.1) (hu : y.1 < Q.t1) :
    er (rate c (damp c.P G b A p M) y) ≤ lowRate c.P Q M y.2 := by
  have hm := FH.QG.SH.MF.cap c (F:=fixed c.P G b) (y:=y) ((le_abs_self _).trans ((move_le hy _).trans hb))
  have hp := hA (point_mem hy ht hu)
  rw [lowRate,eventCap,if_pos (ok_mem hy),← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le))
  simp only [rate,damp,fixed,hit,if_pos hp,mul_one,sub_eq_add_neg,Real.exp_add]
  exact le_of_eq (by ring)

theorem low_exp (h : Setup rk X Cs ps c Cb C₀ K w)
    (hg : Safe c G F Q s) (hv : Ceiling F V) (hl : 1 ≤ Q.len)
    (E : ExtM) (lam : Record) (ℓ : List Ev) :
    energy c E Q lam G [] F ℓ ≤ cycle c.P V * Q.vol := by
  have tq := c.P.hτ
  have he := net_nonpos hg.edge
  have ho := BR.occ_bounds Q lam.wlo (events lam Q G ℓ)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ho (abs_nonneg c.P.μ)) tq.le
  rw [← abs_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self (c.P.μ * occupation Q lam.wlo
    (events lam Q G ℓ))) tq.le
  have h4 : pot c.Φ E Q lam G ℓ ≤ c.P.ε₀*(3*Q.vol) := (le_abs_self _).trans
    (FH.U.phi_boundF h.prior.c11 h.prior.par.2.2.2.1 hl E G.marks _)
  have h5 := hv Q lam.wlo (events lam Q G ℓ)
  unfold energy cycle
  rw [show premium [] = 0 by rfl]
  linarith only [he,h2,h3,h4,h5]

theorem low_pt (h : Setup rk X Cs ps c Cb C₀ K w) (hb : n3 b ≤ 1) (hA : region Q ⊆ A)
    (hg : Safe c G (damp c.P G b A p M) Q s)
    (hv : Ceiling (damp c.P G b A p M) V) (hl : 1 ≤ Q.len)
    (E : ExtM) (lam : Record) (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1) :
    cash rk c E Q lam G [] (damp c.P G b A p M) ℓ ≤ er (Real.exp (cycle c.P V * Q.vol)) *
      (ℓ.map fun y => lowRate c.P Q M y.2).prod := by
  rw [cash]
  split_ifs with hh
  swap
  · exact zero_le _
  have hr : ∀ y ∈ ℓ, er (rate c (damp c.P G b A p M) y) ≤ lowRate c.P Q M y.2 :=
    fun y hy => low_cap hb hA (hh.1 y hy) (ht y hy).1 (ht y hy).2
  have hpow := ENNReal.ofReal_le_one.mpr (pow_le_one₀ (g_nonneg c) (g_le c) (n:=nSrc Q G))
  have he := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (low_exp h hg hv hl E lam ℓ))
  rw [show odds rk c.P c.H [] Q lam G ℓ = 1 by rfl,mul_one,mul_comm _ (er (Real.exp (energy ..)))]
  exact mul_le_mul' he ((mul_le_of_le_one_left' hpow).trans (crossing ℓ hr))

#print axioms low_pt

theorem low_bound (h : Setup rk X Cs ps c Cb C₀ K w)
    (hb : n3 b ≤ 1) (hA : region Q ⊆ A)
    (hv : Ceiling (damp c.P G b A p M) V) (hl : 1 ≤ Q.len)
    (hs : 0 ≤ s) (hr : s < c.r₀)
    (hp : cycle c.P V + Real.exp (-M) * (4224 * c.P.τ) ≤ c.P.p) :
    Bound rk c G (damp c.P G b A p M) Q s (c.P.p * Q.vol) := by
  intro hg Fl hf lam E _ _
  have hn := small_flags hf h.paper.hk hs hr
  subst Fl
  have hl' : Q.t0 < Q.t1 := by unfold Box.t1;linarith
  have ht := c.P.hτ
  let B := er (Real.exp (cycle c.P V * Q.vol))
  have hh := HX.Cu.exp_sum (lowRate c.P Q M) hl' (by positivity) (low_sum c.P Q M) B
  rw [mass_eq]
  refine le_trans ?_ (hh.trans ?_)
  · refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun e =>
      setLIntegral_mono' (Sx_meas Q.t0 Q.t1 n) fun ts hts => ?_
    have hx : ∀ y ∈ lst ts e, Q.t0 < y.1 ∧ y.1 < Q.t1 := by
      intro y hy
      rw [lst,List.mem_ofFn'] at hy
      obtain ⟨i,rfl⟩ := hy
      exact hts.2 i
    have hm := low_pt h hb hA hg hv hl E lam hx
    rw [List.map_ofFn,List.prod_ofFn] at hm
    exact hm
  · unfold B
    rw [er_exp,FH.F4.card_sites,show Q.t1-Q.t0 = Q.len by unfold Box.t1; ring]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hv' := mul_le_mul_of_nonneg_right hp (volume_nn Q)
    unfold Box.vol at hv' ⊢
    linarith only [hv']

#print axioms low_bound
end FH.I17
