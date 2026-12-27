/- Eventual insertion control requires only the existing marked
   prior and the physical tie at large sides. -/
import FH.J18_Run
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

open FH.R8.Q
open FHG (RankRule)
variable {rk : RankRule} {X : Fixd} {Cp ν₀ : ℝ}
  {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

theorem uniform [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (hν : 0 ≤ ν₀) (hμ : 0 ≤ c.cμ) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hA : ∀ S s, A.P S s → FH.DT.MarkedP rk X Cp S s)
    (hok : ∀ n, SOk P₀ c (R.S n))
    (sn : ∀ᶠ n in atTop, (∃ Φ, FH.KQ.Sup (R.S n) Φ) ∧ F4.PTie (R.S n).P ν₀)
    (lim : Density R g q) (z : V3_D) :
    ∃ U > 0, ∃ H > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
      ∀ lam, Best S c.str Q (a • z) lam → Scope P₀ c S Q a (a • z) lam (|q z|+3) U H := by
  have sup := sn.mono fun _ h => h.1
  obtain ⟨U,hU,ins⟩ := insertions hν hμ hA hok sn
  obtain ⟨T,hT,press⟩ := J13.pressure h0 hμ p4 sup lim
  refine ⟨U,hU,T*(2+n3 ((2:ℝ) • z)^2), by positivity,?_⟩
  filter_upwards [J14.samples h0 h16 sup lim z,eventually_ge_atTop (1:ℕ)] with j s j1
  filter_upwards [s,ins j j1,press,small R j,J8.side_est R j ((2:ℝ) • z) 0 one_pos]
    with n s i p h y
  intro S D Q a lam w
  have u := s lam w
  have d := ((exact_origin y.1).2.1).le.trans y.2.1
  exact ⟨u,hU.le,by positivity,h,double_bound u p hT.le h d y.2.2.2,i⟩

end FH.J18
#print axioms FH.J18.uniform
