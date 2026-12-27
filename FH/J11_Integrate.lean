/- Piecewise constant two-field bound, including the cost of
   crossing moves and the two end words. -/
import FH.J11_Split
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J11
open FH FH.HX.Cu FH.HX.Cu.J9 FH.BR FH.QG.SH.MF Classical
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b h : V3_D} {n : ℕ}
  {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
variable {ι : Type} {I : Finset ι} {Z : ι → Box} {U : Set ℝ} {i₀ : ι} {C : Finset Site}
open FH.HX.Cu.KQ (InB recP_str)


def mgf (S : State) (b h : V3_D) (Q B : Box) (lam : Record) :=
  J9.hist S b Q lam (fun ℓ => er (Real.exp (score S.P B lam h ℓ)))

lemma division (D : Dv I Z Q U) (hi : i₀ ∈ I) (hs : FH.KQ.Sup S Φ)
    (hb : FHG.n3 b ≤ 1) (hl : Unrestricted 16 Q lam)
    (hc : ∀ t e, Q.t0 < t → t < Q.t1 → t ∉ U → e.ok Q.sites →
      Cr I Z t e → e ∈ evs C) {Y : ι → ℝ}
    (hu : ∀ i ∈ I, openSup S 16 (Z i) (field i₀ b h i) ≤ (Y i : EReal)) :
    mgf S b h Q (Z i₀) lam ≤
      er (Real.exp (2 * ((∑ i ∈ I, (bdC (Z i)).card : ℕ) * S.P.ε₀) +
        (4 * (∑ i ∈ I, (Z i).sites.card : ℕ) + ∑ i ∈ I, Y i) +
        2*S.P.τ*(evs C).card*Q.len)) := by
  have wall : InB Q lam := fun a ha => ⟨(hl _ ha).1,(hl _ ha).2.1,(hl _ ha).2.2.1⟩
  have τ := S.P.hτ
  have law : Split Q I Z U (raised S.P Φ b h Q (Z i₀) lam) (pieces Z i₀ S.P Φ b h lam) (margin I Z S.P.ε₀) (jump S.P C) := split_law D hi hs hb h wall hc
  have bound := law.integrate D (raised_meas hs _ _ _ _ _) (fun _ _ _ _ => pay_meas hs _ _ _)
    (U := fun i => er (Real.exp (Y i))) (fun i he L u v => by
      rw [pieces,pay_eq hs]
      exact K.up_iff.1 ((le_iSup₂_of_le (recP _ _ _ _ _)
        (recP_str (by norm_num) D he hl L u v) le_rfl).trans (hu i he)))
    (by positivity) (jump_sum _ _)
  rw [raised_eq hs,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    FHGR.er_exp_sum] at bound
  unfold mgf
  refine bound.trans ((mul_le_mul_right' (mul_le_mul_left' (mul_le_mul_right' (pow16 _) _) _) _).trans_eq ?_)
  rw [margin,er_exp,er_exp,er_exp]

end FH.J11
#print axioms FH.J11.division
