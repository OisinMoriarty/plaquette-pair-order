/- The two trace charges split at a fixed level, with a shared
   tolerance. -/
import FH.J23_Rates
import FH.J23_Uniform
import FH.J21_Law
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}

variable {q : Slot} {U : ℝ}

open FH.HX.Sh (ind_t ind_f ind_le ind_meas)
variable {G : ℕ → V3_D → ℝ} {Y : V3_D → ℝ} {L : ℕ}


def allowance (ω a d : ℝ) := ω/2 * (a^2*d^3)

def over (P : Params) (a ω : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (cp : ℕ) (lam : Record) (o : Site) (I : Finset ℕ)
    (u : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  FH.HX.Sh.ind (er (allowance ω a Q.s) < bill P a v Q k hk cp lam o I u t ℓ)

lemma over_meas (P : Params) (a ω : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (cp : ℕ) (lam : Record) (o : Site) (I : Finset ℕ)
    (u : Draw Q.s k cp) (t : ℝ) : Meas (over P a ω v Q k hk cp lam o I u t) :=
  fun n ev => ind_meas (measurableSet_lt measurable_const (bill_meas P a v Q k hk cp lam o I u t n ev))

lemma half (s : Frame P₀ c S Q a b lam C k cp U)
    (hw : 0 < ω) (o : Site) (v : V3_D)
    (h : tail k L (levels S.P Q.s k) (factor U v) Q.s a S.P.σ ≤
      ω/128 * (a^2*Q.s^3)) :
    J12.Cost S b Q lam (over S.P a ω v Q k s.hk cp lam o (Finset.Ico L (levels S.P Q.s k)))
      (er (1/64)) := by
  let A := allowance ω a Q.s
  have z : 0 < A := by have := s.room.1; have := s.ap; unfold A allowance;positivity
  have p := (fine_cost s o v L).mul (er (1/A)) ENNReal.ofReal_ne_top
  refine p.mono (fun u t _ => J11.hist_mono fun ℓ => ?_) ?_
  · unfold over
    by_cases g : er A < bill S.P a v Q k s.hk cp lam o (Finset.Ico L (levels S.P Q.s k)) u t ℓ
    · rw [ind_t g]
      refine le_trans ?_ (mul_le_mul_left' g.le _)
      rw [← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ z.ne',ENNReal.ofReal_one]
    · rw [ind_f g]
      exact zero_le _
  · rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div,div_le_iff₀ z,one_mul]
    exact h.trans_eq (by unfold A allowance;ring)

def Tail (R : Run A P₀ c) (cp : ℕ) (z v : V3_D) (k : ℕ) (hk : 5 ≤ k) (ω : ℝ) (L : ℕ) :=
  ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → ∀ o : Site,
      J12.Cost S (a • z) Q lam (over S.P a ω v Q k hk cp lam o
        (Finset.Ico L (levels S.P Q.s k))) (er (1/64))

end FH.J23
#print axioms FH.J23.half
