/- Uniform estimates for marks and the doubled field along a run. -/
import FH.J18_Rate
import FH.J18_Tilt
import FH.J13_Pressure
import FH.J14_Mean
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J18
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

open FH.J14 (Sample)
variable {H : ℝ}


def scale (a : ℝ) (Q : Box) := a^2 * Q.vol
def mass (S : State) (Q : Box) (a B : ℝ) := er (Real.exp (S.P.p*Q.vol + B * scale a Q))

structure Scope (P₀ : Params) (c : DConst) (S : State) (Q : Box) (a : ℝ)
    (b : V3_D) (lam : Record) (C U H : ℝ) : Prop extends Sample P₀ c S Q a b lam C where
  u : 0 ≤ U
  h : 0 ≤ H
  small : Q.s^(2+S.P.σ) ≤ scale a Q
  dbl : Zfree S ((2:ℝ) • b) .open_ Q lam ≤ J18.mass S Q a H
  ins : ∃ Φ, FH.KQ.Sup S Φ ∧ KBound S.P Q.L1 Φ U

lemma Scope.mpos (s : Scope P₀ c S Q a b lam C U H) : 0 < Q.L1 := by
  have p := s.cube.s1.symm
  exact_mod_cast (zero_lt_one.trans_le (s.size.trans_eq p) : 0 < (Q.L1:ℝ))

lemma Scope.size2 (s : Scope P₀ c S Q a b lam C U H) : Q.s^2 ≤ Q.s^(2+S.P.σ) := by
  rw [← Real.rpow_natCast Q.s 2]
  exact Real.rpow_le_rpow_of_exponent_le s.size (by push_cast;linarith [s.ok.exp.σpos])

lemma Scope.cost (s : Scope P₀ c S Q a b lam C U H) :
    J17.cost S.P Q.L1 U + (Q.L1+1) ≤ S.P.p * Q.vol + (U+2)*scale a Q := by
  rw [J17.cost,s.cube.s1,s.vol]
  have q := s.small
  have q' := mul_le_mul_of_nonneg_left q s.u
  linarith [s.size,s.size2,show Q.s ≤ Q.s^2 by nlinarith [s.size]]

lemma double_bound (s : Sample P₀ c S Q (aR S.P D) (aR S.P D • z) lam C)
    (ph : J13.Press S D H) (hu : 0 ≤ H)
    (h : Q.s^(2+S.P.σ) ≤ scale (aR S.P D) Q)
    (d : Q.s ≤ D) (b : n3 (aR S.P D • ((2:ℝ) • z)) ≤ 1) :
    Zfree S ((2:ℝ) • (aR S.P D • z)) .open_ Q lam ≤
      mass S Q (aR S.P D) (H * (2 + n3 ((2:ℝ) • z)^2)) := by
  have u : F8.Large Q Q.s := ⟨s.cube.s1.ge,s.cube.s2.ge,s.cube.s3.ge⟩
  rw [smul_comm]
  refine (ph Q.s s.size d _ b Q u lam s.wall).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  rw [FH.KQ.n3_smul s.ap.le]
  have z : Q.s^(-1+S.P.σ)*Q.vol = Q.s^(2+S.P.σ) := by
    rw [s.vol,← Real.rpow_natCast Q.s 3,← Real.rpow_add (zero_lt_one.trans_le s.size)]
    congr 1;push_cast;ring
  unfold scale at h ⊢
  linarith only [mul_le_mul_of_nonneg_left (z.le.trans h) hu]

end FH.J18
#print axioms FH.J18.double_bound
