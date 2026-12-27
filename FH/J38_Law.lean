import FH.J38_Six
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

def Frozen (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) :=
  ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) →
    ∀ (g : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R g q →
    ∀ cp : ℕ, (cp : ℝ) = c.cP → b₀ ∣ cp →
    ∀ z (k : ℕ), 5 ≤ k → Icy R cp z k

theorem d17_of_frozen [FHGR.U.Item3] {C₁ C₂ cper Cq : ℝ} {Ok : State → ℝ → Prop}
    (hν : 0 ≤ ν₀) (hμ : 0 ≤ c.cμ) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hA : ∀ S s, A.P S s → FH.DT.MarkedP rk X₀ Cp S s)
    (hok : ∀ S D, StateOk P₀ c S → Ok S D → SOk P₀ c S)
    (sn : ∀ R : Run A P₀ c, (∀ n, Ok (R.S n) (R.D n)) →
      ∀ᶠ n in atTop, (∃ Φ, FH.KQ.Sup (R.S n) Φ) ∧ F4.PTie (R.S n).P ν₀)
    (hc : 0 < cper) (j16 : K.J16 A P₀ c Ok cper Cq)
    (e : P₀.ζ = 1-P₀.θ₁/2) (ice : Frozen A P₀ c Ok) : FH.X.D_17'c A P₀ c Ok :=
  J29.d17_of_six hν hμ h0 h16 p4 hA hok sn hc j16
    fun R h g q lim cp hcp dv z _ _ k hk =>
      test hν hμ h0 h16 p4 hA (fun n => hok _ _ (R.ok n) (h n)) (sn R h)
        lim hcp e hk (ice R h g q lim cp hcp dv z k hk)

end FH.J38
#print axioms FH.J38.d17_of_frozen
