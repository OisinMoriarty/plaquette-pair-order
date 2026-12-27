/- The remaining tests after clock and crossing excess control. -/
import FH.J21_Rates
import FH.J19_Law
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J21
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)
open FH.J14 (Sample)
variable {ι : Type} {x : ℝ≥0∞}

open FH.J18 (fee billG penalty Paid Scope coef scale)
open FH.HX.Cu.J9 (cross)
open FHGR (nx gs gs_cons gaps_sorted)
variable {E H U : ℝ} {y : Ev}


structure Surface (P : Params) (a ω : ℝ) (v : V3_D) (Qv : Box) (k : ℕ) (r : Record) : Prop where
  t6a : ∀ p ∈ coreTiles P Qv k, Bad P P.h₀ p.1 r p.2 → p.2.width p.1 < Qv.s ^ P.ζ
  t6b : open Classical in ∑ p ∈ (coreTiles P Qv k).filter (fun p => Bad P P.h₀ p.1 r p.2), p.2.width p.1 ^ 3 ≤
    Qv.s ^ (-10 * P.σ) * (a ^ 2 * Qv.s ^ 3)
  trace : ∑ p ∈ coreTiles P Qv k, p.2.width p.1 ^ 3 *
    hfun (flux P p.1 r p.2 / p.2.width p.1 ^ 2 - a * p.2.f.dot v) ≤ ω * (a ^ 2 * Qv.s ^ 3)

def miss (P : Params) (a ω : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (cp : ℕ) (o : Site) (i : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  let V := plot Q k cp o i t
  let r := J10.read (coreBox V k hk) lam ℓ
  FH.HX.Sh.ind (¬ Surface P a ω v V k r)

def Surf (R : Run A P₀ c) (cp : ℕ) (z v : V3_D) (k : ℕ) (hk : 5 ≤ k) (ω : ℝ) :=
  ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → ∀ o : Site,
      J12.Cost S (a • z) Q lam (miss S.P a ω v Q k hk lam cp o) (er (1/16))

lemma pt {i : Draw Q.s k cp} (s : Sample P₀ c S Q a b lam C)
    (big : (S.P.B:ℝ) ≤ Q.s/2^k) (reg : J20.Valid Q.L1 ℓ)
    (hr : Real.exp 1 ≤ DT.threshold S.P Q.L1) (hk : 5 ≤ k) :
    J19.miss S.P a ω v Q k hk lam cp o i θ ℓ ≤
      test S.P Q a k cp o i θ ℓ + miss S.P a ω v Q k hk lam cp o i θ ℓ := by
  by_cases t : test S.P Q a k cp o i θ ℓ < 1
  · refine le_trans ?_ le_add_self
    unfold J19.miss miss
    by_cases u : Surface S.P a ω v (plot Q k cp o i θ) k
        (J10.read (coreBox (plot Q k cp o i θ) k hk) lam ℓ)
    · rw [ind_f (not_not.mpr ⟨u.t6a,u.t6b,test_low s big reg hr hk t,u.trace⟩)]
      exact zero_le _
    · rw [ind_t u]
      exact FH.HX.Sh.ind_le _
  exact (le_trans (FH.HX.Sh.ind_le _) (le_of_not_gt t)).trans le_self_add

lemma rest (s : Scope P₀ c S Q a b lam C U H)
    (h : DT.Charge.Rates S.P Q.L1) (p : Real.exp 1 ≤ DT.threshold S.P Q.L1)
    (big : (S.P.B:ℝ) ≤ Q.s/2^k)
    (l : rate C U H k cp * (levels P₀ Q.s k:ℝ) * Q.s^(P₀.ζ+10*P₀.σ-1) ≤ 1/16)
    (r : Room Q.s k cp)
    (t : J12.Cost S b Q lam (miss S.P a ω v Q k hk lam cp o) (er (1/16))) :
    J12.Cost S b Q lam (J19.miss S.P a ω v Q k hk lam cp o) (er (1/8)) := by
  obtain ⟨Φ,sup⟩ := s.rep
  refine ((test_cost s h r o).add t sup (fun i t _ => test_meas _ _ _ _ _ _ i t)).mono
    (fun i t _ => J20.valid_mono s.cube (fun _ _ _ reg => pt s.toSample big reg p hk)) ?_
  refine (add_le_add (ENNReal.ofReal_le_ofReal l) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)];norm_num

end FH.J21
#print axioms FH.J21.pt
#print axioms FH.J21.rest
