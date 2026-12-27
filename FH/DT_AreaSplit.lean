/-
An area estimate for arbitrary divisions. Unlike pressure_split, the cost of crossing a piece boundary now accounts for the time during which the boundary is present.
-/
import FH.DT_AreaInt
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {A : Finset FreeEvent}

variable {W : Raw} {K : ℝ≥0∞} {G : Loc ι} {U : ι → ℝ≥0∞}
theorem area_integrate (D : Dv I B (FHG.tbox m m) S) (u : Split (FHG.tbox m m) S I B W K (toll P β (alphabet m)) G)
    (mW : ∀ n ev, Measurable fun ts => W n ts ev)
    (mG : ∀ L i, MM (G L i))
    (localBound : ∀ L i, i ∈ I → J (B i).t0 (B i).t1 (G L i) ≤ U i) :
    J (FHG.tbox m m).t0 (FHG.tbox m m).t1 (FH.HX.Sh.up W) ≤ K * (∏ i ∈ I, U i) * er (Real.exp (∑ i ∈ I, rimFee P β (B i))) := by
  rw [shuffleT (up_meas W mW) (FHG.tbox m m).t0 (FHG.tbox m m).t1 (Cr_meas I B)]
  refine le_trans ?_ (rim_bound P β D (K * ∏ i ∈ I, U i))
  refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun e => lintegral_mono_ae
    ((ae_restrict_iff' (Sx_meas _ _ k)).2 ((ne_ae' D.cnt.countable).mono fun s h1 hs => ?_))
  by_cases c1 : ∀ i, Cr I B (s i) (e i)
  swap; · rw [ind_f c1, zero_mul]; exact zero_le _
  rw [ind_t c1,one_mul]
  refine le_trans ?_ (mul_le_mul_left' (rim_cover P β D hs h1 c1) (K * ∏ i ∈ I, U i))
  rw [mul_right_comm K]
  refine le_trans ?_ (inside D (mG (lst s e)) (localBound _) _)
  refine J_le (D.cnt.union (Set.finite_range s)).countable fun n t v ht h2 => ?_
  by_cases c2 : ∀ x ∈ ms t v, ¬ Cr I B x.1 x.2
  swap; · rw [ind_f c2, zero_mul]; exact zero_le _
  have b : ∀ x ∈ ms t v, ∃ i ∈ I, inP (B i) x.1 x.2 := fun x hx => by
    have e := c2 x hx
    unfold Cr at e
    push_neg at e
    exact e
  rw [ind_t c2,one_mul,ind_t b,one_mul]
  exact split_apply u hs ht c1 c2 h1 h2

def areaCeiling (P : Params) (Φ : FHG.MPot) (m : ℕ) (str ε₀ β : ℝ)
    (I : Finset ι) (B : ι → Box) (bs : ι → Fin 3 → ℝ) : ℝ≥0∞ :=
  er (Real.exp (seamCost m ε₀ + pieceCost I B ε₀)) *
    (∏ i ∈ I, cap P Φ str B bs i) * er (Real.exp (∑ i ∈ I, rimFee P β (B i)))

theorem word_area (hd : b₀ ∣ m) (hm : 2 ≤ m) (w : Word) (h0 : 0 ≤ str)
    (D : Dv I B (FHG.tbox m m) S)
    (hΦ : FHGR.U.PotOkM ε₀ (Φp z m)) (p : Priced P m S I B bs β X)
    (mx : HM X) :
    J 0 m (FH.HX.Sh.up (incoming P (tor Φp z) m X w)) ≤
    areaCeiling P (Φp z m) m str ε₀ β I B bs := by
  have split := field_split hd hm w D alphabet_all hΦ p
  have meas : ∀ n ev, Measurable fun ts => incoming P (tor Φp z) m X w n ts ev :=
    fun n ev => (wT_meas (tor_meas hΦ.toPotOkM) 0 w ev).mul (mx w n ev)
  have h := area_integrate D split meas (mm_loc hΦ) (local_cap D hΦ hm h0)
  rw [tlen hm,show (FHG.tbox m m).t0 = 0 by rfl] at h
  exact h

theorem pressure_area (hd : b₀ ∣ m) (hm : 2 ≤ m) (h0 : 0 ≤ str)
    (D : Dv I B (FHG.tbox m m) S)
    (hΦ : FHGR.U.PotOkM ε₀ (Φp z m)) (p : Priced P m S I B bs β X)
    (mx : HM X) :
    ZperF P (tor Φp z) m 0 X ≤
      4 ^ (m ^ 2) * areaCeiling P (Φp z m) m str ε₀ β I B bs := by
  rw [zperF_eq]
  have ht : 0 < m := by omega
  have sx : ∀ n : ℕ, simplex (cubeBox (m / b₀)) n = Sx 0 (m : ℝ) n := by
    intro n
    unfold simplex Sx
    rw [(cube_len hd ht).1,(cube_len hd ht).2]
  simp only [sx]
  let U := areaCeiling P (Φp z m) m str ε₀ β I B bs
  refine le_trans (b:=∑ _w : WW m, U) (Finset.sum_le_sum fun w _ => ?_) ?_
  · refine le_trans (le_of_eq (J_up (a:=0) (b:=m) (incoming P (tor Φp z) m X (FH.KQ.w0 m w))).symm) ?_
    exact word_area hd hm _ h0 D hΦ p mx
  · rw [Finset.sum_const,Finset.card_univ,cardWW hd ht,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end Partition
end FH.DT
#print axioms FH.DT.Partition.pressure_area


