/- Cost of all records for an arbitrary macroscopic box, and the size of
   the rectangular core under any placement of the virtual cube. -/
import FH.J8_Core
import FH.J8_Mass
import FH.J8_Rect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR FH.T.U FH.R8 FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

local notation "er" => ENNReal.ofReal
variable {R : Run A P₀ c} {κ : ℝ}

lemma near (r : Rect R q 16) (hκ : 0 < κ) (z : V3_D) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ Q : Box, Span Q (κ*R.D n) (R.D n/κ) →
    ∀ {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)},
      Family Q F dat G →
      mass (R.S n) (aR (R.S n).P (R.D n) • z) Q F dat G ≤ er (Real.exp
        ((R.S n).P.p * Q.vol +
          aR (R.S n).P (R.D n)^2 * Q.vol * (q z + δ))) := by
  let ε := δ * κ^3 / 2
  let K := (16 + 1536 * P₀.τ) * κ⁻¹^2
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [r κ hκ z ε he,seam_ev R K he] with n u s
  intro Q h F dat G fam
  refine (family_up (u Q (span_iff.2 h)) fam).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have y := fee_le (R.S n).P h.hi1 h.hi2 h.hi3
  rw [(R.ok n).same.τ,div_eq_inv_mul] at y
  have i : fee (R.S n).P Q ≤ ε * TR (R.S n).P (R.D n) :=
    y.trans ((show _ = K * R.D n ^ 2 by unfold K; ring).le.trans s)
  have lo := vol_low h hκ (zero_lt_one.trans_le (R.one n))
  unfold TR ε at i ⊢
  linarith only [i,mul_le_mul_of_nonneg_left lo
    (show 0 ≤ aR (R.S n).P (R.D n) ^ 2 * δ by positivity)]

def ratio (j : ℕ) : ℝ := 1 / 2^(j+2)
lemma ratio_pos (j : ℕ) : 0 < ratio j := by unfold ratio; positivity

lemma at_core (R : Run A P₀ c) (k : ℕ) (hk : 5 ≤ k) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ V : Box, V.IsNearCube 0 → V.s = dj (R.D n) j →
      Span (coreBox V k hk) (ratio j * R.D n) (R.D n / ratio j) := by
  filter_upwards [R.top.eventually (FHGR.DN_low j), side_est R j 0 0 one_pos,
    R.top.eventually ((side_top j).eventually_ge_atTop (1024 * k))] with n lo h big
  intro V v e
  rw [DN_eq] at lo
  have eq : V.s = side (R.D n) j := by
    rw [e]; simp only [dj,Qj,cubeBox,max_eq_left h.1,side]
  have sp := dim_core v hk (eq.symm ▸ big)
  have l : ratio j * R.D n ≤ V.s/2 := by
    rw [eq]
    calc ratio j * R.D n = R.D n / 2^(j+1) / 2 := by unfold ratio;rw [pow_succ _ (j+1)]; field_simp
      _ ≤ _ := by gcongr
  have u : 2 * V.s ≤ R.D n / ratio j := by
    rw [eq,ratio,one_div,div_inv_eq_mul]
    have p : (2:ℝ) ≤ 2^(j+2) := le_self_pow₀ (by norm_num) (by omega)
    rw [mul_comm]
    exact mul_le_mul h.2.1 p (by norm_num) (zero_le_one.trans (R.one n))
  exact ⟨l.trans sp.lo1,l.trans sp.lo2,l.trans sp.lo3,
    sp.hi1.trans u,sp.hi2.trans u,sp.hi3.trans u⟩

end FH.J8
#print axioms FH.J8.near
#print axioms FH.J8.at_core
