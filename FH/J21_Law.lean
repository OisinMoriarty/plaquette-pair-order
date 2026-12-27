/- From Test 6 and the trace alone, derive the placement law. -/
import FH.J21_Surface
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

open FHG (RankRule)
variable {rk : RankRule} {X : Fixd} {Cp ν₀ : ℝ}
  {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

theorem surf [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (hν : 0 ≤ ν₀) (hμ : 0 ≤ c.cμ) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hA : ∀ S s, A.P S s → FH.DT.MarkedP rk X Cp S s)
    (hok : ∀ n, SOk P₀ c (R.S n))
    (sn : ∀ᶠ n in atTop, (∃ Φ, FH.KQ.Sup (R.S n) Φ) ∧ F4.PTie (R.S n).P ν₀)
    (lim : Density R g q) (cp' : (cp:ℝ) = c.cP) (sf : Surf R cp z v k hk ω) :
    J19.Surf R cp z v k hk ω := by
  obtain ⟨U,_,H,_,s⟩ := J18.uniform hν hμ h0 h16 p4 hA hok sn lim z
  filter_upwards [s,sf] with j u t
  filter_upwards [u,t,room R k j cp',side R j k (rate (|q z|+3) U H k cp)]
    with n u t r x
  intro S D Q a lam h o
  have s := u lam h
  obtain ⟨b,p,big,l⟩ := x s.cube
  exact rest s b p big l r (t lam h o)

def AllSurf (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) :=
  ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) →
    ∀ (g : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R g q →
    ∀ cp : ℕ, (cp : ℝ) = c.cP → b₀ ∣ cp →
    ∀ z v, HasGrad q z v → ∀ (k : ℕ) (hk : 5 ≤ k), ∀ ω > 0,
      Surf R cp z v k hk ω

theorem d17_of_six_trace [FHGR.U.Item3] {C₁ C₂ cper Cq : ℝ} {Ok : State → ℝ → Prop}
    (hν : 0 ≤ ν₀) (hμ : 0 ≤ c.cμ) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hA : ∀ S s, A.P S s → FH.DT.MarkedP rk X Cp S s)
    (hok : ∀ S D, StateOk P₀ c S → Ok S D → SOk P₀ c S)
    (sn : ∀ R : Run A P₀ c, (∀ n, Ok (R.S n) (R.D n)) →
      ∀ᶠ n in atTop, (∃ Φ, FH.KQ.Sup (R.S n) Φ) ∧ F4.PTie (R.S n).P ν₀)
    (hc : 0 < cper) (j16 : K.J16 A P₀ c Ok cper Cq)
    (sf : AllSurf A P₀ c Ok) : FH.X.D_17'c A P₀ c Ok :=
  J19.d17_of_surface hν hμ h0 h16 p4 hA hok sn hc j16
    fun R h g q lim cp hcp dv z v hg k hk ω hw =>
      surf hν hμ h0 h16 p4 hA (fun n => hok _ _ (R.ok n) (h n)) (sn R h) lim hcp
        (sf R h g q lim cp hcp dv z v hg k hk ω hw)

end FH.J21
#print axioms FH.J21.surf
#print axioms FH.J21.d17_of_six_trace
