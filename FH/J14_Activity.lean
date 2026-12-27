/- The exponential activity estimate and its first-moment corollary. -/
import FH.J14_Poisson
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J14
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.J11 (hist_mono hist_add hist_const hist_mul)

def bill (P₀ : Params) (c : DConst) := FH.KQ.Kb P₀.τ c.cμ + factor P₀

lemma activity (hs : StateOk P₀ c S) (h0 : 0 ≤ c.str) (sup : FH.KQ.Sup S Φ)
    (hb : n3 b ≤ 1) (hl : 1 ≤ Q.len) (lam : Record) :
    hist S b Q lam tilt ≤ er (Real.exp (bill P₀ c * Q.vol)) := by
  rw [hist_eq sup]
  have hν := (J8.fixed hs h0 sup).nu
  have k := BR.kernelF_le (P := S.P) (g := 0) (b := b) (Ψ := FHG.PhiOnM Φ Q .open_ []) (Q := Q)
    (w := lam.wlo) (w' := lam.whi) (pres := lam.timed) (f := fun fl => tilt (lst fl.2.1 fl.2.2))
    (c := 1) (A := (2 * S.P.τ * |c.cμ| + 14) * Q.vol) hb ENNReal.one_ne_top
    fun _ ts ev => by
      rw [one_mul]
      exact FH.HX.Ex.weight_le6 hs.eps sup.2.small hs.mu hν le_rfl zero_le_one hb (fun x => by
        exact FH.U.phi_boundF (Φ := Φ)
          ⟨(FH.T.potOk_iff (Φ := Φ)).1 sup.2.toPotOkM,sup.2.empty,sup.2.conn⟩
          hs.eps hl .open_ [] x) _ _ _ ts ev
  rw [one_mul] at k
  refine k.trans ((mul_le_mul_left' (poisson S.P hb Q) _).trans_eq ?_)
  rw [er_exp, bill, factor,factor, FH.KQ.Kb,hs.same.τ]
  congr 2
  ring

lemma exp_to_first (hs : FH.KQ.Sup S Φ)
    {M t : ℝ} (hM : 0 ≤ M) (ht : 1 ≤ t*M) (f : List Ev → ℝ)
    (mg : hist S b Q lam (fun l => er (Real.exp (t*f l))) ≤
      er (Real.exp (t*M)) * Zfree S b .open_ Q lam) :
    hist S b Q lam (fun l => er (f l)) ≤ er (2*M) * Zfree S b .open_ Q lam := by
  let e := t*M
  let c := er M * er (Real.exp (-e))
  let g := fun l => er (Real.exp (t*f l))
  have fin : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine (hist_mono (g := fun l => er M + c * g l) ?_).trans ?_
  · intro l
    simpa only [zero_add,sub_zero] using J11.scalar hM ht (f l) 0
  rw [hist_add hs (f := fun _ => er M) (fun _ _ => measurable_const),
    hist_const,hist_mul fin]
  refine (add_le_add le_rfl (mul_le_mul_left' mg c)).trans_eq ?_
  unfold c e
  rw [← mul_assoc,mul_assoc (er M) _ (er (Real.exp _)),er_exp,neg_add_cancel,
    Real.exp_zero,ENNReal.ofReal_one,mul_one,← add_mul,← ENNReal.ofReal_add hM hM,two_mul]

end FH.J14
#print axioms FH.J14.activity
#print axioms FH.J14.exp_to_first
