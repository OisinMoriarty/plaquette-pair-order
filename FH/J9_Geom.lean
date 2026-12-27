/- Uniform controls for every placement in the geometry of D.17'. -/
import FH.J9_Seq
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.DR FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {Ok : State → ℝ → Prop}
    {R : Run A P₀ c} {cper Cq : ℝ} {j k : ℕ} {z v : V3_D} {D δ : ℝ}


variable {V : Box} {hk : 5 ≤ k}

def radius (j k : ℕ) : ℝ := 1 / 2^(j+1) / 2^(k+1)
lemma rad_pos (j k : ℕ) : 0 < radius j k := by unfold radius; positivity
lemma rad_le (j k : ℕ) : radius j k ≤ 1 := by
  unfold radius
  exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
    (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))

lemma geometry (R : Run A P₀ c) (j k : ℕ) (hk : 5 ≤ k) :
    ∀ᶠ n in atTop, ∀ V : Box, V.IsNearCube 0 → V.s = dj (R.D n) j →
      FHGR.InB (Qj (R.D n) j) (coreBox V k hk) (floorSize V.s k) →
      (0 < V.s ∧ V.s ≤ R.D n) ∧ (Qj (R.D n) j).vol ≤ 8*(coreBox V k hk).vol ∧
      Layout (Qj (R.D n) j) (coreBox V k hk) (floorSize V.s k) (R.D n) ∧
      radius j k * R.D n ≤ floorSize V.s k := by
  filter_upwards [R.top.eventually (FHGR.DN_low j),side_est R j 0 0 one_pos,
    R.top.eventually ((side_top j).eventually_ge_atTop (1024 * k)),
    R.top.eventually ((side_top j).eventually_ge_atTop (2^(k+1)))] with n lo h big one
  rw [DN_eq] at lo
  intro V v e geo
  obtain ⟨_,eq,w,vol⟩ := exact_origin h.1
  have eq' := e.trans eq
  have vp : 0 < V.s := by rw [eq']; exact lt_of_lt_of_le (by positivity) one
  have vm := eq'.le.trans h.2.1
  have sp := dim_core v hk (eq'.symm ▸ big)
  have low : 1 ≤ floorSize V.s k := by
    rw [floorSize,eq',le_div_iff₀ (by positivity),one_mul]; exact one
  have x := w.le.trans h.2.1
  refine ⟨⟨vp,vm⟩,?_,⟨geo,low,x,x,(FH.KQ.cb_len h.1).le.trans h.2.1⟩,?_⟩
  · rw [vol,← eq']
    rw [div_eq_inv_mul] at sp
    linarith only [vol_low sp (by norm_num) vp]
  · rw [floorSize,eq',radius,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right lo (by positivity)

lemma quote (r : J8.Rect R q 16) (j k : ℕ) (z : V3_D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let a := aR S.P D
    ∀ u, radius j k * D ≤ u → Quote S (a • z) u D (S.P.p + a^2*q z) (ε * TR S.P D) := by
  filter_upwards [r _ (rad_pos j k) z ε he] with n hn
  intro S D a u hu Q hQ
  have le : D ≤ D / radius j k := by
    rw [le_div_iff₀ (rad_pos j k)]
    exact mul_le_of_le_one_right (zero_le_one.trans (R.one n)) (rad_le j k)
  refine (hn Q (span_iff.2 ⟨hu.trans hQ.lo1,hu.trans hQ.lo2,hu.trans hQ.lo3,
    hQ.hi1.trans le,hQ.hi2.trans le,hQ.hi3.trans le⟩)).trans (EReal.coe_le_coe_iff.2 ?_)
  unfold a S D
  exact le_of_eq (by ring)

end FH.J9
#print axioms FH.J9.geometry
#print axioms FH.J9.quote
