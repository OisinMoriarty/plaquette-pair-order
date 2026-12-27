/-
  Integrated marked cut estimate with retained flags, arbitrary graph and one rate cost for crossing events.
-/
import FH.SH_MFactor
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

open FH.BR
variable {rk : RankRule} {c : Case} {E : ExtM} {Fl : List Flag} {Fi : ι → List Flag}
variable {F : Tilt G} {κ : FreeEvent → ℝ≥0∞} {fee : ℝ}

theorem cap (c : Case) {y : Ev} (h : F.mv y ≤ 1) : rate c F y ≤ 8 * c.P.τ := by
  have he := (Real.exp_le_exp.mpr h).trans exp_one_le
  have hτ := c.P.hτ
  have ha : amplitude c.P c.g y.2 ≤ 2 * c.P.τ := by
    cases y.2 with
    | move => simp only [amplitude];linarith
    | pin =>
      have h2 : Real.sqrt 2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (Real.sqrt_nonneg _) (g_le c)).trans h2) hτ.le
  unfold rate
  exact (mul_le_mul ha he (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

def cutFee (c : Case) (I : Finset ι) (B : ι → Box) (Q : Box) (Cs : Finset Site) (fee : ℝ) :=
  margin I B c.P.ε₀ fee + 4 * (∑ i ∈ I, (B i).sites.card : ℕ) +
  8 * c.P.τ * (evs Cs).card * Q.len

theorem cut (hm : FH.U.MeasOk rk) (D : Dv I B Q S)
    (hΦ : FH.U.PotOkM c.P.ε₀ c.Φ) (he : FH.U.ExtOk E Q lam) (hw : Unrestr Q lam)
    (hF : AddVert F) (hmF : IsMeas F)
    (hr : ∀ e, Full Q G e → F.edge e ≤ (G.edge e).charge)
    (hf : Retain I B Fl Fi fee)
    (hc : ∀ y : Ev, Q.t0 < y.1 → y.1 < Q.t1 → y.2.ok Q.sites → F.mv y ≤ 1)
    {Cs : Finset Site}
    (hC : ∀ t ev, Q.t0 < t → t < Q.t1 → t ∉ S → ev.ok Q.sites → Cr I B t ev → ev ∈ evs Cs)
    {U : ι → ℝ≥0∞} (hu : ∀ i ∈ I, ∀ r, Unrestr (B i) r →
      mass (B i) (cash rk c .open_ (B i) r G (Fi i) F) ≤ U i) :
    mass Q (cash rk c E Q lam G Fl F) ≤
      er (Real.exp (cutFee c I B Q Cs fee)) * ∏ i ∈ I, U i := by
  classical
  let κ : FreeEvent → ℝ≥0∞ := fun ev => if ev ∈ evs Cs then er (8 * c.P.τ) else 0
  have hκ : ∑' ev, κ ev ≤ er (8 * c.P.τ * (evs Cs).card) := by
    rw [tsum_eq_sum (s:=evs Cs) fun ev h => if_neg h,
      Finset.sum_congr rfl fun ev h => if_pos h, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_comm]
  have hcap : CapRate I B Q S c F κ := by
    intro y h1 h2 h3 h4 h5
    unfold κ
    rw [if_pos (hC _ _ h1 h2 h3 h4 h5)]
    exact ENNReal.ofReal_le_ofReal (cap c (hc _ h1 h2 h4))
  have hp : plain lam := fun a ha => (hw a ha).1
  have hτ := c.P.hτ
  have h := Split.integrate (avoid D G) (factor rk D hΦ he hw hF hr hf hcap)
    (cash_borel hm hΦ E Q hp G Fl hmF)
    (fun i L u v => cash_borel hm hΦ .open_ (B i) (half_plain hp _ _ _ _) G (Fi i) hmF)
    (U:=U) (fun i hi L u v => hu i hi _ (recP_unr D hi hw L u v)) (by positivity) hκ
  refine h.trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  refine (mul_le_mul'
    (mul_le_mul' le_rfl (mul_le_mul' (pow16 _) le_rfl)) le_rfl).trans_eq ?_
  simp only [cutFee,← er_exp]
  ac_rfl

#print axioms cut
end FH.QG.SH.MF
