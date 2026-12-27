/-
Measurability and uniform comparison of half-integer open slabs to the same physical free energy.
-/
import FH.P84A_HalfEnergy
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

def densityH (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (i k : PA.KT d)
    (L : List Ev) : ℝ≥0∞ :=
  if legal d L ∧ run (acts d L) (canonicalWord i) = some (canonicalWord k) then
    er (factor P L) * er (Real.exp (priceH P Φ d a b (canonicalWord i) (acts d L)))
  else 0

def sampleH (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (i k : PA.KT d) : Integrand :=
  FH.HX.Sh.up fun _ ts ev => densityH P Φ d a b i k (lst ts ev)

def openHalf (P : Params) (Φ : MPot) (d : ℕ) (a : ℤ) (u : ℕ) (i k : PA.KT d) :=
  J (half a) (half (a+u)) (sampleH P Φ d a (a+u) i k)

theorem sampleH_list (hs : FH.HX.Cu.Srt L) :
    sampleH P Φ d a b i k L = densityH P Φ d a b i k L := by
  obtain ⟨n,ts,ev,h',rfl⟩ := srt_get L hs
  unfold sampleH
  rw [← ms_list,up_eq _ _ h']

theorem sampleH_mm (hΦ : FHG.PotOkM ε Φ) : MM (sampleH P Φ d a b i k) := by
  refine up_meas _ (fun n ev => ?_)
  have h : FH.P.TameA fun ts : Fin n → ℝ => R4.bT d ts ev :=
    FH.P.TameA.ofFn fun j => (tunits d (ev j),(ev j).isPin)
  simp only [densityH,factor_lst,legal_lst,acts_lst]
  refine Measurable.ite ?_ (measurable_const.mul (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ?_))) measurable_const
  · exact (MeasurableSet.const _).inter (measurableSet_setOf.mpr
      (h.run _ (fun o => o = some (canonicalWord k))))
  · exact ((h.occ (canonicalWord i) (fun v => (count (sites d) v : ℝ)) (half a) (half b)).const_mul
      (P.τ * P.μ)).add (energy_meas hΦ h _ _ _ _)

theorem pad_point (hΦ : FHG.PotOkM ε Φ) (P : Params) (a b : ℤ) (i k : PA.KT d)
    (L : List Ev) :
    densityH P Φ d a b i k L ≤
      er (Real.exp ((18+2*|P.τ*P.μ|)*(d:ℝ)^2)) * density P Φ d a (b+1) i k L := by
  unfold densityH density
  split
  next h =>
    have loss := (abs_le.mp (pad_price hΦ P d a b (canonicalWord i) (acts d L))).1
    rw [mul_left_comm (er (Real.exp _)) (er (factor _ _)),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (by linarith only [loss]))) _
  next => exact zero_le _

theorem pad_matrix (hd : 2 ≤ d) (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (P : Params) (a : ℤ) (u : ℕ) (i k : PA.KT d) :
    openHalf P Φ d a u i k ≤
      er (Real.exp ((18+2*|P.τ*P.μ|)*(d:ℝ)^2)) * W P Φ d (u+1) i k := by
  rw [← translate hd hΦ ch P a,show a + ((u+1:ℕ):ℤ) = a + u + 1 by omega,
    openHalf,windowW,← J_mul (sample_mm hΦ)]
  refine ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (fun ev => ?_))
  have sub : Sx (half a) (half (a+u)) n ⊆ Sx a (((a+u+1):ℤ):ℝ) n := by
    refine fun ts h => ⟨h.1,fun q => ?_⟩
    have k := h.2 q
    unfold half at k
    push_cast at k ⊢
    constructor <;> linarith
  refine le_trans ?_ (lintegral_mono_set sub)
  refine setLIntegral_mono' (Sx_meas _ _ _) (fun ts h => ?_)
  simp only [sampleH,sample,up_eq _ _ h.1]
  exact pad_point hΦ _ _ _ _ _ _

theorem unit_upper (hd : 0 < d) (hΦ : FHG.PotOkM ε Φ) (P : Params) :
    Fu P Φ d 1 ≤ (5+2*|P.τ*P.μ|+528*P.τ)*(d:ℝ)^2 := by
  have hτ := P.hτ
  let N := (d:ℝ)^2
  let D := allowance P d 1 + (FH.P.evs d).card * P.τ
  have h (i k : PA.KT d) : W P Φ d 1 i k ≤ er (Real.exp D) := by
    rw [W_eq,Nat.cast_one]
    have e := exp_sum (rate P d) (show (0:ℝ) < (1:ℕ) by norm_num)
      (by positivity) (rate_sum P d) (er (Real.exp (allowance P d 1)))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,Nat.cast_one,sub_zero,mul_one] at e
    refine le_trans ?_ e
    exact ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (fun ev =>
      lintegral_mono (fun ts => density_bound hΦ le_rfl P i k ts ev)))
  have w : O10.whole (W P Φ d) 1 ≤ er (Real.exp (2*N + (2*N + D))) := by
    refine le_trans (b:=(∑ _i : PA.KT d, ∑ _k : PA.KT d, er (Real.exp D)))
      (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun k _ => h i k)) ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast]
    rw [Real.exp_add (2*N) (2*N+D),Real.exp_add (2*N) D,
      ENNReal.ofReal_mul (Real.exp_pos (2*N)).le, ENNReal.ofReal_mul (Real.exp_pos (2*N)).le]
    have e := ENNReal.ofReal_le_ofReal (dim d)
    exact mul_le_mul' e (mul_le_mul_right' e _)
  rw [mass_eq hΦ P d le_rfl,ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    Real.exp_le_exp] at w
  refine w.trans ?_
  have e := mul_le_mul_of_nonneg_right (FH.HX.U.evs_c hd) hτ.le
  have b : allowance P d 1 = |P.τ*P.μ| * (2*N) + N := by
    simp [allowance,N,block_card,tbox,Box.vol,pow_two]
  unfold D
  rw [b]
  unfold N
  linarith

def halfFee (P : Params) := 67+4*|P.τ*P.μ|+528*P.τ

theorem openHalf_le (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε Φ)
    (ch : Chron (fun Y h => Φ Y h [])) (P : Params) (a : ℤ) (hu : 1 ≤ u) :
    ∑ i, ∑ k, openHalf P Φ d a u i k ≤
      er (Real.exp (Fu P Φ d u + halfFee P * (d:ℝ)^2)) := by
  have s := (slab hd hΦ ch (C:=44) le_rfl P).sub u 1 hu le_rfl
  have t := unit_upper (by omega : 0 < d) hΦ.toPotOkM P
  refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun k _ => pad_matrix hd hΦ.toPotOkM ch P a u i k))) ?_
  simp only [← Finset.mul_sum]
  rw [show (∑ i, ∑ k, W P Φ d (u+1) i k) = O10.whole (W P Φ d) (u+1) from rfl,
    mass_eq hΦ.toPotOkM P d (by omega),← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  unfold halfFee
  linarith

theorem openHalf_model {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
    {F : Fix3} {q : Par} {μ : ℝ}
    (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε
      (Pref (FH.P.modelP D (FH.R6.prefB D base cst)) F q μ d))
    (m : ℝ) (a : ℤ) (hu : 1 ≤ u) :
    let M := FH.P.modelP D (FH.R6.prefB D base cst)
    let P := prm M F q μ m
    let Ψ := Pref M F q μ d
    ∑ i, ∑ k, openHalf P Ψ d a u i k ≤
      er (Real.exp (Fu P Ψ d u + halfFee P * (d:ℝ)^2)) :=
  openHalf_le hd hΦ (model D base cst F q μ d) _ a hu

#print axioms sampleH_list
#print axioms sampleH_mm
#print axioms pad_point
#print axioms pad_matrix
#print axioms unit_upper
#print axioms openHalf_le
#print axioms openHalf_model
end FH.P84A
