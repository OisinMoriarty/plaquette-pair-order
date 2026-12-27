/- Actual parameters and mass lower bound, uniformly over the
   nearly maximizing walls, after j and n have become large. -/
import FH.J14_Activity
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J14
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}


structure Sample (P₀ : Params) (c : DConst) (S : State) (Q : Box)
    (a : ℝ) (b : V3_D) (lam : Record) (C : ℝ) : Prop where
  ok : StateOk P₀ c S
  pos : 0 ≤ c.str
  rep : ∃ Φ, FH.KQ.Sup S Φ
  cube : Exact Q
  len : 1 ≤ Q.len
  low : 1 ≤ a^2 * Q.vol
  ap : 0 < a
  au : a ≤ 1
  tilt : n3 b ≤ 1
  price : 0 ≤ C
  mass : er (Real.exp (S.P.p * Q.vol - C*(a^2*Q.vol))) ≤ Zfree S b .open_ Q lam
  wall : Unrestricted 16 Q lam

variable {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

lemma enough (R : Run A P₀ c) (j : ℕ) :
    ∀ᶠ n in atTop, let S := R.S n; let D := R.D n; let Q := Qj D j
      1 ≤ aR S.P D ^ 2 * Q.vol := by
  filter_upwards [J8.side_est R j 0 1 one_pos] with n s
  obtain ⟨i,-,cost,-⟩ := s
  obtain ⟨-,e,-,vol⟩ := exact_origin i
  have h : 1 ≤ side (R.D n) j := by
    have l := FH.R8.cube_long (dIdx (R.D n) j)
    rwa [←e]
  dsimp only
  rw [vol]
  simpa using (one_le_pow₀ h (n:=2)).trans (by simpa using cost :
    _ ≤ aR (R.S n).P (R.D n) ^ 2 * side (R.D n) j ^ 3)

lemma samples (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (sn : ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (lim : Density R g q) (z : V3_D) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → Sample P₀ c S Q a (a • z) lam (|q z|+3) := by
  obtain ⟨j₀,h⟩ := lim.1
  filter_upwards [eventually_ge_atTop j₀,
    (lim.2 z).eventually (le_mem_nhds (show q z - 1 < q z by linarith))] with j hj d
  filter_upwards [h j hj z 1 one_pos,sn,J8.side_est R j z 0 one_pos,enough R j]
    with n l s w e
  intro S D Q a lam h
  obtain ⟨Φ,sup⟩ := s
  have t := R.ok n
  have hb := w.2.2.2
  refine ⟨t,h0,⟨Φ,sup⟩,exact_Q D j,FH.R8.cube_long _,e,
    a_pos (zero_lt_one.trans_le (R.one n)) _,
    Real.rpow_le_one_of_one_le_of_nonpos (R.one n) (neg_nonpos.2 (t.exp.θpos.trans t.exp.θγ).le),
    hb,by positivity,?_,h.wall16 h16⟩
  have lo := EReal.coe_le_coe_iff.1
    (l.1.trans_eq (open_real (J8.fixed t h0 sup) hb (dIdx D j)).symm)
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (FH.KQ.low_iff.1 h.near)
  have E : 1 ≤ a^2*Q.vol := e
  have ll : S.P.p * Q.vol + a^2*Q.vol*(g j z - 1) ≤ (openSup S c.str Q (a • z)).toReal := lo
  linarith only [ll,E,mul_le_mul_of_nonneg_left
    (by linarith [neg_le_abs (q z)] : - |q z| -1 ≤ g j z)
    (zero_le_one.trans E)]

end FH.J14
#print axioms FH.J14.samples
