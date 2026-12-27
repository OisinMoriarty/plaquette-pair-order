/-
Open slabs at any common fractional offset. Both lost end pieces together have length one.
-/
import FH.P84A_HalfMass
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

variable {δ : ℝ}

def offset (a : ℤ) (δ : ℝ) : ℝ := a + δ

theorem offset_cells (z : 0 < δ) (o : δ < 1) (a b s : ℤ) :
    (offset a δ ≤ (s:ℝ) ∧ (s:ℝ)+1 ≤ offset b δ) ↔ a+1 ≤ s ∧ s < b := by
  unfold offset
  constructor
  · rintro ⟨p,q⟩
    have u : (a:ℝ) < s := by linarith
    have v : (s:ℝ) < b := by linarith
    exact ⟨by have := Int.cast_lt.mp u; omega,Int.cast_lt.mp v⟩
  · rintro ⟨p,q⟩
    have u : (a:ℝ)+1 ≤ s := by exact_mod_cast p
    have v : (s:ℝ)+1 ≤ b := by exact_mod_cast (show s+1 ≤ b by omega)
    constructor <;> linarith

def occOffset (d : ℕ) (a b : ℤ) (δ : ℝ) (w : Word) (l : List Timed) : ℝ :=
  ∫ t in offset a δ..offset b δ, (count (sites d) (wordAt w l t) : ℝ)

theorem offset_occ (z : 0 < δ) (o : δ < 1) (d : ℕ) (a b : ℤ) (w : Word) (l : List Timed) :
    |occ d a (b+1) w l - occOffset d a b δ w l| ≤ 2*(d:ℝ)^2 := by
  let f (t : ℝ) := (count (sites d) (wordAt w l t) : ℝ)
  have margin (t u : ℝ) (p : t ≤ u) : |∫ x in t..u, f x| ≤ 2*(d:ℝ)^2*(u-t) := by
    have h : ∀ x ∈ Set.uIoc t u, ‖f x‖ ≤ 2 * ((sites d).card : ℝ) := by
      intro x _
      have g := count_rng (sites d) (wordAt w l x)
      rw [Real.norm_eq_abs,abs_of_nonneg g.1]
      exact g.2
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.mpr p),sites_card,Nat.cast_pow]
  have r := margin a (offset a δ) (by unfold offset; linarith)
  have s := margin (offset b δ) ((b+1:ℤ):ℝ) (by unfold offset; push_cast; linarith)
  have e : occ d a (b+1) w l - occOffset d a b δ w l =
      (∫ t in (a:ℝ)..offset a δ, f t) + (∫ t in offset b δ..((b+1:ℤ):ℝ), f t) := by
    unfold occ occOffset
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (cnt_ii w l (sites d) a (offset a δ)) (cnt_ii _ _ _ _ _),
        ← intervalIntegral.integral_add_adjacent_intervals
          (cnt_ii w l (sites d) (offset a δ) (offset b δ)) (cnt_ii _ _ _ _ _)]
    unfold f
    ring
  rw [e]
  exact (abs_add_le _ _).trans ((add_le_add r s).trans_eq (by unfold offset; push_cast; ring))

def priceOffset (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (δ : ℝ) (w : Word)
    (l : List Timed) : ℝ :=
  P.τ * P.μ * occOffset d a b δ w l + energy Φ d (a+1) b ⟨w,l⟩

theorem offset_price (hΦ : FHG.PotOkM ε Φ) (z : 0 < δ) (o : δ < 1) (P : Params)
    (d : ℕ) (a b : ℤ) (w : Word) (l : List Timed) :
    |price P Φ d a (b+1) w l - priceOffset P Φ d a b δ w l| ≤ (18+2*|P.τ*P.μ|)*(d:ℝ)^2 := by
  unfold price priceOffset
  rw [add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (offset_occ z o d a b w l) (abs_nonneg _))
    (pad_energy hΦ d a b ⟨w,l⟩)).trans_eq (by ring)

def densityOffset (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (δ : ℝ) (i k : PA.KT d)
    (L : List Ev) : ℝ≥0∞ :=
  if legal d L ∧ run (acts d L) (canonicalWord i) = some (canonicalWord k) then
    er (factor P L) * er (Real.exp (priceOffset P Φ d a b δ (canonicalWord i) (acts d L)))
  else 0

def sampleOffset (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (δ : ℝ) (i k : PA.KT d) : Integrand :=
  FH.HX.Sh.up fun _ ts ev => densityOffset P Φ d a b δ i k (lst ts ev)

def openOffset (P : Params) (Φ : MPot) (d : ℕ) (a : ℤ) (u : ℕ) (δ : ℝ) (i k : PA.KT d) :=
  J (offset a δ) (offset (a+u) δ) (sampleOffset P Φ d a (a+u) δ i k)

theorem sampleOffset_list (hs : FH.HX.Cu.Srt L) :
    sampleOffset P Φ d a b δ i k L = densityOffset P Φ d a b δ i k L := by
  obtain ⟨n,ts,ev,h',rfl⟩ := srt_get L hs
  unfold sampleOffset
  rw [← ms_list,up_eq _ _ h']

theorem sampleOffset_mm (hΦ : FHG.PotOkM ε Φ) : MM (sampleOffset P Φ d a b δ i k) := by
  refine up_meas _ (fun n ev => ?_)
  have h : FH.P.TameA fun ts : Fin n → ℝ => R4.bT d ts ev :=
    FH.P.TameA.ofFn fun j => (tunits d (ev j),(ev j).isPin)
  simp only [densityOffset,factor_lst,legal_lst,acts_lst]
  refine Measurable.ite ?_ (measurable_const.mul (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ?_))) measurable_const
  · exact (MeasurableSet.const _).inter (measurableSet_setOf.mpr
      (h.run _ (fun o => o = some (canonicalWord k))))
  · exact ((h.occ (canonicalWord i) (fun v => (count (sites d) v : ℝ))
      (offset a δ) (offset b δ)).const_mul (P.τ * P.μ)).add (energy_meas hΦ h _ _ _ _)

theorem offset_point (hΦ : FHG.PotOkM ε Φ) (z : 0 < δ) (o : δ < 1) (P : Params)
    (a b : ℤ) (i k : PA.KT d) (L : List Ev) :
    densityOffset P Φ d a b δ i k L ≤
      er (Real.exp ((18+2*|P.τ*P.μ|)*(d:ℝ)^2)) * density P Φ d a (b+1) i k L := by
  unfold densityOffset density
  split
  next h =>
    have loss := (abs_le.mp (offset_price hΦ z o P d a b (canonicalWord i) (acts d L))).1
    rw [mul_left_comm (er (Real.exp _)) (er (factor _ _)),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (by linarith only [loss]))) _
  next => exact zero_le _

theorem offset_matrix (hd : 2 ≤ d) (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (z : 0 < δ) (o : δ < 1) (P : Params) (a : ℤ) (u : ℕ) (i k : PA.KT d) :
    openOffset P Φ d a u δ i k ≤
      er (Real.exp ((18+2*|P.τ*P.μ|)*(d:ℝ)^2)) * W P Φ d (u+1) i k := by
  rw [← translate hd hΦ ch P a,show a + ((u+1:ℕ):ℤ) = a + u + 1 by omega,
    openOffset,windowW,← J_mul (sample_mm hΦ)]
  refine ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (fun ev => ?_))
  have sub : Sx (offset a δ) (offset (a+u) δ) n ⊆ Sx a (((a+u+1):ℤ):ℝ) n := by
    refine fun ts h => ⟨h.1,fun q => ?_⟩
    have k := h.2 q
    unfold offset at k
    push_cast at k ⊢
    constructor <;> linarith
  refine le_trans ?_ (lintegral_mono_set sub)
  refine setLIntegral_mono' (Sx_meas _ _ _) (fun ts h => ?_)
  simp only [sampleOffset,sample,up_eq _ _ h.1]
  exact offset_point hΦ z o _ _ _ _ _ _

theorem openOffset_le (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε Φ)
    (ch : Chron (fun Y h => Φ Y h [])) (z : 0 < δ) (o : δ < 1) (P : Params)
    (a : ℤ) (hu : 1 ≤ u) :
    ∑ i, ∑ k, openOffset P Φ d a u δ i k ≤
      er (Real.exp (Fu P Φ d u + halfFee P * (d:ℝ)^2)) := by
  have s := (slab hd hΦ ch (C:=44) le_rfl P).sub u 1 hu le_rfl
  have t := unit_upper (by omega : 0 < d) hΦ.toPotOkM P
  refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun k _ => offset_matrix hd hΦ.toPotOkM ch z o P a u i k))) ?_
  simp only [← Finset.mul_sum]
  rw [show (∑ i, ∑ k, W P Φ d (u+1) i k) = O10.whole (W P Φ d) (u+1) from rfl,
    mass_eq hΦ.toPotOkM P d (by omega),← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  unfold halfFee
  linarith

theorem openOffset_model {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
    {F : Fix3} {q : Par} {μ : ℝ}
    (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε
      (Pref (FH.P.modelP D (FH.R6.prefB D base cst)) F q μ d))
    (z : 0 < δ) (o : δ < 1) (m : ℝ) (a : ℤ) (hu : 1 ≤ u) :
    let M := FH.P.modelP D (FH.R6.prefB D base cst)
    let P := prm M F q μ m
    let Ψ := Pref M F q μ d
    ∑ i, ∑ k, openOffset P Ψ d a u δ i k ≤
      er (Real.exp (Fu P Ψ d u + halfFee P * (d:ℝ)^2)) :=
  openOffset_le hd hΦ (model D base cst F q μ d) z o _ a hu

theorem openOffset_half (P : Params) (Φ : MPot) (d : ℕ) (a : ℤ) (u : ℕ) :
    openOffset P Φ d a u (1/2) = openHalf P Φ d a u := rfl

#print axioms offset_cells
#print axioms offset_occ
#print axioms offset_price
#print axioms sampleOffset_list
#print axioms sampleOffset_mm
#print axioms offset_point
#print axioms offset_matrix
#print axioms openOffset_le
#print axioms openOffset_model
#print axioms openOffset_half
end FH.P84A
