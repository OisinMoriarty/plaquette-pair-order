/- For D.17′ it remains to control the gap bill and surface tests.
   No clock-count or clock-to-plane avoidance hypothesis is needed. -/
import FH.J16_Miss
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J16
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)
open FH.J14 (Sample)
variable {ι : Type} {x : ℝ≥0∞}


def Rest (R : Run A P₀ c) (cp : ℕ) (z v : V3_D) (k : ℕ) (hk : 5 ≤ k) (ω : ℝ) :=
  ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → ∀ o : Site,
      J12.Cost S (a • z) Q lam (unpaid S.P a ω v Q k hk lam cp o) (er (1/4))

lemma select (s : Sample P₀ c S Q a (a • z) lam C)
    (rm : Room Q.s k cp)
    (hs : (S.P.B:ℝ) ≤ Q.s)
    (h1 : J15.coeff P₀ c C k cp / Q.s^(3*P₀.σ) ≤ 1/8)
    (h2 : 8 * J14.rate P₀ c C * Q.s^4 * qAp P₀ Q.s ≤ 1/8)
    (rest : J12.Cost S (a • z) Q lam (unpaid S.P a ω v Q k hk lam cp o) (er (1/4))) :
    cheap S Q lam a ω z v k hk cp o := by
  have hb : 0 < S.P.B := by
    obtain ⟨i,hi⟩ := s.ok.d1.Bdy
    rw [hi,b₀];positivity
  obtain ⟨Φ,sup⟩ := s.rep
  have t2 := J15.inc_cost s rm o
  have t3 := bad_cost s hb hs k cp o
  refine (t2.add (t3.add rest sup (fun i t _ => (bad_joint _ _ _ _ _ _).meas t)) sup
    (fun i t _ => J15.inc_meas _ _ _ _ _ i t)).mono (fun i t ht => mono ?_) ?_
  · exact fun _ sr m => fail_cost rm.1 hk i (eligible s.cube rm hk o i ht).1.1 sr m
  refine (add_le_add (ENNReal.ofReal_le_ofReal h1)
    (add_le_add (ENNReal.ofReal_le_ofReal h2) le_rfl)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (0:ℝ) ≤ 1/4),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem law (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (sn : ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} (lim : Density R g q)
    (cp' : (cp:ℝ) = c.cP) (p : Rest R cp z v k hk ω) :
    J12.Law R cp z v k hk ω := by
  filter_upwards [p,J14.samples h0 h16 sn lim z] with j r s
  let C := |q z|+3
  filter_upwards [r,s,J12.room R k j cp',(side_growth R j).eventually_ge_atTop (P₀.B:ℝ),
    rates R j (by norm_num : (0:ℝ) < 1/8) (J15.coeff P₀ c C k cp) (8*J14.rate P₀ c C)]
      with n rest sample room big num
  intro S D Q a lam h o
  exact select (sample lam h) room (by rw [(R.ok n).same.B] at *; exact big)
    num.1 num.2 (rest lam h o)

end FH.J16
#print axioms FH.J16.law
