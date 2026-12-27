/-
Uniform bare exponential moment of the number of moves, using the true periodic potential.
-/
import FH.DT_Meas
import FH.DT_Moment
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

open Classical
variable {P P₀ : Params} {m : ℕ} {Φ : ℕ → History → ℝ} {w : V3_D}
    {S : State} {c : DConst} {A : PriorPreds} {D : ℝ}

theorem cube_v (hd : b₀ ∣ m) (hm : 0 < m) :
    (cubeBox (m/b₀)).vol = (m:ℝ)^3 := by
  have k : 1 ≤ m / b₀ := (Nat.one_le_div_iff (by norm_num [b₀])).2 (Nat.le_of_dvd hm hd)
  rw [cb_vol k,show (b₀:ℝ)*(m/b₀:ℕ) = m by exact_mod_cast Nat.mul_div_cancel' hd]

theorem occ_bare (hd : b₀ ∣ m) (hm : 0 < m) (x : Word) (l : List Timed) :
    |occupation (cubeBox (m/b₀)) x l| ≤ 2 * (m:ℝ)^3 := by
  unfold occupation
  rw [(cube_len hd hm).1,(cube_len hd hm).2,cube_sites hd hm]
  have u := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (m:ℝ))
    (C := 2 * (bxS m (0,0)).card)
    (f := fun t => (count (bxS m (0,0)) (wordAt x l t) : ℝ)) fun t _ => FH.P.cnt_bd _ _
  rw [sub_zero,abs_of_nonneg (Nat.cast_nonneg m),card_bxS] at u
  refine u.trans_eq ?_
  push_cast; ring

theorem qcoord (hw : Real.sqrt (V3_D.sq w) ≤ 1/2) (i : Fin 3) : |w i| ≤ 1 := by
  have h : w i ^ 2 ≤ V3_D.sq w := Finset.single_le_sum (f := fun j => w j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [abs_le]
  obtain ⟨_,e⟩ := Real.sqrt_le_iff.1 hw
  constructor <;> nlinarith

theorem bare_field (hd : b₀ ∣ m) (hm : 0 < m) (hw : Real.sqrt (V3_D.sq w) ≤ 1/2)
    (hv : |P.ν - 1| ≤ 1/400) (x : Word) (l : List Timed) {n : ℕ} (ev : Fin n → FreeEvent) :
    ∑ i, w i * current P (cubeBox (m/b₀)) ev (occupation (cubeBox (m/b₀)) x l) i ≤
      4*n + 4*(m:ℝ)^3 := by
  let Q := cubeBox (m/b₀)
  let a := occupation Q x l
  have h : ∀ i, w i * current P Q ev a i ≤ |current P Q ev a i| := fun i => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (qcoord hw _)
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Fin.sum_univ_three]
  have u : |current P Q ev a 0| ≤ 2*n := FH.P.disp_bd ev true
  have v : |current P Q ev a 1| ≤ 2*n := FH.P.disp_bd ev false
  have r : |P.ν| ≤ 2 := by rw [abs_le] at hv ⊢; constructor <;> linarith
  have k : |current P Q ev a 2| ≤ 4*(m:ℝ)^3 := by
    change |a - P.ν * (cubeBox (m/b₀)).vol| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [cube_v hd hm,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^3)]
    have ha : |a| ≤ 2*(m:ℝ)^3 := occ_bare hd hm x l
    linarith [mul_le_mul_of_nonneg_right r (show (0:ℝ) ≤ (m:ℝ)^3 by positivity)]
  linarith

theorem eps_le (hs : SOk P₀ c S) (pr : SPrior_D A c S D) : S.P.ε₀ ≤ 1 :=
  le_trans (by simpa using mul_le_mul_of_nonneg_left pr.df hs.eps) pr.e1

theorem tor_size {Φp : State → ℕ → FHG.MPot} (hs : SOk P₀ c S)
    (pr : SPrior_D A c S D) (pf : FHG.PotOkM S.P.ε₀ (Φp S m)) (h : History) :
    |tor Φp S m h| ≤ (m : ℝ)^3 := by
  have card : (FHG.tcells m m).card = m^3 := by
    unfold FHG.tcells
    change (bxS m (0,0) ×ˢ Finset.Ico (0:ℤ) m).card = _
    rw [Finset.card_product,card_bxS,Int.card_Ico]
    simp; ring
  unfold tor
  refine (FH.P.PhiT_bd pf _ _ _ _ _).trans ?_
  rw [card,Nat.cast_pow]
  exact mul_le_of_le_one_right (by positivity) (eps_le hs pr)

def actA (P₀ : Params) := P₀.τ/2*Real.exp 5
def actB (P₀ : Params) (c : DConst) := 2*P₀.τ*|c.cμ|+5
def enumX (h : THist) := er (Real.exp (h.2.length:ℝ))

theorem act_bound (hd : b₀ ∣ m) (hm : 0 < m) (hw : Real.sqrt (V3_D.sq w) ≤ 1/2)
    (hs : SOk P₀ c S) (pr : SPrior_D A c S D) (vf : ∀ h, |Φ m h| ≤ (m:ℝ)^3)
    (x : Word) {n : ℕ} (ev : Fin n → FreeEvent) (ts : Fin n → ℝ) :
    wT S.P Φ m w x ev ts * enumX (tH x ts ev) ≤
      HX.Sh.ind (∀ i, Mv m (ev i)) * er (Real.exp (actB P₀ c * (m:ℝ)^3) * (actA P₀)^n) := by
  unfold wT
  split
  next h =>
    have mv : ∀ i, Mv m (ev i) := fun i => by
      obtain ⟨x,o,a,b,a',b',e,u,t⟩ := h.1 i
      rw [cube_sites hd hm] at u
      exact ⟨x,o,a,b,a',b',e,u,t⟩
    have τ := P₀.hτ
    have e : enumX (tH x ts ev) = er (Real.exp n) := by simp [enumX,tH]
    rw [ind_t mv,one_mul,e,hs.same.τ,← ENNReal.ofReal_mul (by positivity),actA,mul_pow,
      ← Real.exp_nat_mul, mul_assoc,← Real.exp_add,mul_left_comm (Real.exp _),← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    have eμ : |S.P.μ| ≤ |c.cμ| :=
      hs.mu.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hs.eps).trans
        (mul_le_of_le_one_right (abs_nonneg _) (eps_le hs pr)))
    let L := (tH x ts ev).timed m
    have k : P₀.τ*S.P.μ*occupation (cubeBox (m/b₀)) x L ≤ P₀.τ * |c.cμ| * (2*(m:ℝ)^3) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos τ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left eμ τ.le) (occ_bare hd hm x L) (abs_nonneg _) (by positivity)
    have b := bare_field hd hm hw hs.d1.nu x L ev
    have z := (le_abs_self _).trans (vf ⟨x,L⟩)
    unfold actB
    change P₀.τ*S.P.μ*occupation (cubeBox (m/b₀)) x L + _ + Φ m ⟨x,L⟩ + _ ≤ _
    linarith
  · rw [zero_mul]; exact zero_le _


theorem exp_sum {y : ℝ} (h : 0 ≤ y) :
    (∑' n : ℕ, er (y ^ n / n.factorial)) = er (Real.exp y) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial y),
    Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

theorem act_sum (hd : b₀ ∣ m) (hm : 0 < m) (hw : Real.sqrt (V3_D.sq w) ≤ 1/2)
    (hs : SOk P₀ c S) (pr : SPrior_D A c S D) (vf : ∀ h, |Φ m h| ≤ (m:ℝ)^3)
    (x : Word) (n : ℕ) :
    (∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (cubeBox (m / b₀)) n,
      wT S.P Φ m w x ev ts * enumX (tH x ts ev)) ≤
    er (Real.exp (actB P₀ c * (m:ℝ)^3)) * er ((528 * actA P₀ * (m:ℝ)^3)^n / n.factorial) := by
  let Q := cubeBox (m / b₀)
  have k : 1 ≤ m / b₀ := (Nat.one_le_div_iff (by norm_num [b₀])).2 (Nat.le_of_dvd hm hd)
  have hl : Q.len = (m:ℝ) := by rw [cb_len k]; exact_mod_cast Nat.mul_div_cancel' hd
  have sv := DR.simplex_vol Q n
  rw [hl] at sv
  have a : 0 ≤ actA P₀ := by have := P₀.hτ; unfold actA; positivity
  refine le_trans (b := ∑' ev : Fin n → FreeEvent, HX.Sh.ind (∀ i, Mv m (ev i)) *
      er (Real.exp (actB P₀ c * (m:ℝ)^3) * (actA P₀)^n) * er ((m:ℝ)^n / n.factorial)) ?_ ?_
  · refine ENNReal.tsum_le_tsum fun ev => (lintegral_mono (act_bound hd hm hw hs pr vf x ev)).trans ?_
    rw [setLIntegral_const]
    exact mul_le_mul_left' sv _
  · rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right]
    refine (mul_le_mul_right' (mul_le_mul_right' (mv_sum_k m n) _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [mul_pow,← pow_mul]; ring

def actC (P₀ : Params) (c : DConst) := actB P₀ c + 528 * actA P₀ + Real.log 4

theorem act_exp (hd : b₀ ∣ m) (hm : 0 < m) (hw : Real.sqrt (V3_D.sq w) ≤ 1/2)
    (hs : SOk P₀ c S) (pr : SPrior_D A c S D) (vf : ∀ h, |Φ m h| ≤ (m:ℝ)^3) :
    ZperF S.P Φ m w enumX ≤ er (Real.exp (actC P₀ c * (m:ℝ)^3)) := by
  have a : 0 ≤ actA P₀ := by have := P₀.hτ; unfold actA; positivity
  rw [zperF_eq]
  refine (Finset.sum_le_sum fun x _ => ENNReal.tsum_le_tsum (act_sum hd hm hw hs pr vf (w0 m x))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,cardWW hd hm,nsmul_eq_mul,
    ENNReal.tsum_mul_left,exp_sum (by positivity),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Nat.cast_pow,show ((4:ℕ):ℝ) = Real.exp (Real.log 4) by rw [Real.exp_log (by norm_num)]; norm_num,
    ← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Nat.cast_pow]
  have e : (m:ℝ)^2 ≤ (m:ℝ)^3 := pow_le_pow_right₀ (by exact_mod_cast hm) (by norm_num)
  unfold actC
  linarith [mul_le_mul_of_nonneg_right e (Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num))]


theorem zf_exp {X : THist → ℝ} (ms : MeasT Φ m) {L U V : ℝ}
    (hv : er (Real.exp V) ≤ Zper P Φ m w)
    (hu : ZperF P Φ m w (fun h => er (Real.exp (X h))) ≤ er (Real.exp U))
    (h : U ≤ V + L) :
    ZperF P Φ m w (fun x => er (X x)) ≤ (er L + 1)*Zper P Φ m w := by
  let one := fun _ : THist => (1 : ℝ≥0∞)
  let Y := fun x : THist => er L * one x
  let Y' := fun x : THist => er (Real.exp (-L)) * er (Real.exp (X x))
  refine le_trans (b := ZperF P Φ m w (fun x => Y x + Y' x)) ?_ ?_
  · refine zf_mono fun x => ?_
    unfold Y one Y'
    rw [mul_one,← ENNReal.ofReal_mul (by positivity),← Real.exp_add]
    exact (ENNReal.ofReal_le_ofReal (show X x ≤ L + Real.exp (-L + X x) by
      linarith [Real.add_one_le_exp (-L + X x)])).trans ENNReal.ofReal_add_le
  · have y : HM Y := fun _ _ _ => measurable_const
    rw [zf_add ms y]
    unfold Y one Y'
    rw [zf_smul _ ENNReal.ofReal_ne_top,zf_smul _ ENNReal.ofReal_ne_top,ZperF_one,add_mul,one_mul]
    refine add_le_add le_rfl ((mul_le_mul_left' hu _).trans (le_trans ?_ hv))
    rw [← ENNReal.ofReal_mul (by positivity),← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

def lenC (P₀ : Params) (c : DConst) (C₂ : ℝ) := |actC P₀ c| + |c.Mp| + |C₂| + 1

theorem num_bound {Φp : State → ℕ → FHG.MPot}
    (hd : b₀ ∣ m) (hm : 0 < m) (hw : Real.sqrt (V3_D.sq w) ≤ 1/2)
    (hs : SOk P₀ c S) (pr : SPrior_D A c S D) (pf : FHG.PotOkM S.P.ε₀ (Φp S m))
    {A' C₂ : ℝ} (a : A' ≤ C₂ * (m:ℝ)^3)
    (low : lower (S.P.p * (m : ℝ) ^ 3 - A') (Zper S.P (tor Φp S) m w)) :
    ZperF S.P (tor Φp S) m w numX ≤ er (lenC P₀ c C₂ * (m:ℝ)^3) * Zper S.P (tor Φp S) m w := by
  let L := (|actC P₀ c| + |c.Mp| + |C₂|) * (m:ℝ)^3
  have h : actC P₀ c * (m:ℝ)^3 ≤ S.P.p * (m:ℝ)^3 - A' + L := by
    have u : actC P₀ c ≤ S.P.p - C₂ + (|actC P₀ c| + |c.Mp| + |C₂|) := by
      linarith [neg_le_abs S.P.p,hs.pr,le_abs_self c.Mp,le_abs_self (actC P₀ c),le_abs_self C₂]
    unfold L
    linarith [mul_le_mul_of_nonneg_right u (show 0 ≤ (m:ℝ)^3 by positivity)]
  have h1 : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hm)
  refine (zf_exp (X := fun h => (h.2.length : ℝ)) (tor_meas pf) (low_iff.1 low)
    (act_exp hd hm hw hs pr (tor_size hs pr pf)) h).trans (mul_le_mul_right' ?_ _)
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by unfold L; positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold L lenC
  linarith

end FH.DT
#print axioms FH.DT.act_exp
#print axioms FH.DT.num_bound

