/- Compare tilted amplitudes of retained crossing moves with the
   half-action measure. The cost is at most four per crossing. -/
import FH.J9_Words
import FH.J9_Table
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

variable {e : Fin n → FreeEvent} {ts : Fin n → ℝ} {L : ℝ}

lemma rate (P : Params) (hb : FHG.n3 b ≤ 1)
    (ok : ∀ i, (e i).ok Q.sites) (cap : 4 * (n : ℝ) ≤ L) (ts : Fin n → ℝ) :
    er ((lst ts e).map (ampL P 0 b)).prod ≤ er (Real.exp L) * er ((P.τ/2)^n) := by
  have hτ := P.hτ
  rw [prodL le_rfl]
  calc _ ≤ ∏ _ : Fin n, er (2*P.τ) := Finset.prod_le_prod' fun i _ =>
        ENNReal.ofReal_le_ofReal (ampL_le (y := (ts i,e i)) le_rfl zero_le_one hb (ok i))
    _ = er ((4:ℝ)^n) * er ((P.τ/2)^n) := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*P.τ), ← ENNReal.ofReal_mul (by positivity),
          ← mul_pow,show (4:ℝ)*(P.τ/2) = 2*P.τ by ring]
    _ ≤ _ := by
      refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
      calc (4:ℝ)^n ≤ (Real.exp 4)^n := by
              gcongr
              linarith [Real.add_one_le_exp (4:ℝ)]
        _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith)

lemma large_none (cap : ∀ i ∈ F, 4 * ((dat i).n : ℝ) ≤ L)
    (hn : ¬4*(n:ℝ) ≤ L) (u v : Word) :
    pick B lam F dat G (lst ts e) u v = 0 := by
  apply ind_f
  rintro ⟨i,hi,t,_,he,_⟩
  have eq : n = (dat i).n := by simpa [lst] using congrArg List.length he
  exact hn (eq.symm ▸ cap i hi)

lemma price (h : FH.KQ.Sup S Φ) (hb : FHG.n3 b ≤ 1)
    (cap : ∀ i ∈ F, 4 * ((dat i).n : ℝ) ≤ L) :
    retained S.P 0 b Φ Q B lam (pick B lam F dat G) ts e ≤
    er (Real.exp L) * (er ((S.P.τ/2)^n) * ∑ i ∈ F, table S b B (dat i) (G i) n e ts) := by
  unfold retained
  by_cases hn : 4*(n:ℝ) ≤ L
  swap
  · simp only [large_none cap hn,zero_mul,tsum_zero,mul_zero,zero_le]
  by_cases ok : ∀ i, (e i).ok Q.sites
  swap
  · rw [ind_f ok,zero_mul,mul_zero,zero_mul]
    exact zero_le _
  rw [ind_t ok,one_mul,← mul_assoc]
  refine mul_le_mul' ?_ (words_up h)
  exact (mul_le_of_le_one_left (zero_le _) (ind_le _)).trans (rate S.P hb ok hn ts)

theorem integral (h : FH.KQ.Sup S Φ) (hb : FHG.n3 b ≤ 1)
    (fam : Family B F dat G) (cap : ∀ i ∈ F, 4 * ((dat i).n : ℝ) ≤ L)
    (Q : Box) (lam : Record) (C : ℝ≥0∞) :
    (∑' n : ℕ, ∑' e : Fin n → FreeEvent, ∫⁻ ts in Sx Q.t0 Q.t1 n,
      C * retained S.P 0 b Φ Q B lam (pick B lam F dat G) ts e) ≤
    C * er (Real.exp L) * mass S b B F dat G := by
  refine le_trans ?_ (mul_le_mul_left' (all_integrals h fam Q b) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun e => ?_
  have ms : Measurable fun ts => er ((S.P.τ/2)^n) *
      ∑ i ∈ F, table S b B (dat i) (G i) n e ts :=
    (Finset.measurable_sum _ fun i hi => table_meas h b B (fam.meas i hi) n e).const_mul _
  rw [← lintegral_const_mul _ ms]
  refine lintegral_mono fun ts => ?_
  rw [mul_assoc C]
  exact mul_le_mul_left' (price h hb cap) _

end FH.J9
#print axioms FH.J9.integral
