import FH.J37_Gap
import FH.J37_Rate
import FH.J37_Hot
import FH.J29_Law
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J38
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J14 (Sample)
open FH.J23 (Frame)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}
open FHG (RankRule)
variable {rk : RankRule} {X₀ : Fixd} {Cp ν₀ : ℝ}
  {g : ℕ → V3_D → ℝ} {Y : V3_D → ℝ}

def Icy (R : Run A P₀ c) (cp : ℕ) (z : V3_D) (k : ℕ) :=
  ∀ᶠ j in atTop, ∃ H > 0, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → J23.Ice S Q a (a • z) lam k cp H

theorem test [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (hν : 0 ≤ ν₀) (hμ : 0 ≤ c.cμ) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hA : ∀ S s, A.P S s → FH.DT.MarkedP rk X₀ Cp S s)
    (hok : ∀ n, SOk P₀ c (R.S n))
    (sn : ∀ᶠ n in atTop, (∃ Φ, FH.KQ.Sup (R.S n) Φ) ∧ F4.PTie (R.S n).P ν₀)
    (lim : Density R g Y) (cp' : (cp:ℝ) = c.cP)
    (e : P₀.ζ = 1-P₀.θ₁/2) (hk : 5 ≤ k) (ice : Icy R cp z k) : J23.Test6 R cp z k hk := by
  obtain ⟨u,_,h,_,s⟩ := J18.uniform hν hμ h0 h16 p4 hA hok sn lim z
  obtain ⟨U,pu,t⟩ := J23.uniform hμ h0 h16 p4 (sn.mono fun _ r => r.1) lim cp' hk
    FH.QG.SH.Avg.free_trace z
  filter_upwards [s,t,ice] with j sc fr it
  obtain ⟨H,ph,mob⟩ := it
  filter_upwards [sc,fr,mob,J37.clean R j k pu ph,J37.separated R e j,
    J37.hot R j k (J21.rate (|Y z|+3) u h k cp)] with n q v i y w x
  intro S D Q a lam hc o
  have frame := v lam hc
  obtain ⟨rates,hr,bh⟩ := x frame.cube
  exact J36.law frame (q lam hc) rates hr w ph (i lam hc) y bh o

end FH.J38
#print axioms FH.J38.test
