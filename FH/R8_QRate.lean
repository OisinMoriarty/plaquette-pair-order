/-
FH.R8_QRate. Real normalized log supremum for the aligned open cubes.
-/
import FH.R8_QBarrier
import FH.R8_PRate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8.Q
open FH FH.DR
local notation "er" => ENNReal.ofReal
variable {S : State} {Φ : MPot} {cμ str : ℝ}

lemma empty_lower (P : Params) (Q : Box) (b : V3_D) (f : History → ℝ) :
    ∃ r : ℝ, er (Real.exp r) ≤ kernel P 0 b f Q (fun _ => Letter.e) (fun _ => Letter.e) [] := by
  let v := (Fin.elim0 : Fin 0 → FreeEvent)
  let x : History := ⟨fun _ => Letter.e, []⟩
  let r := (∑ i, b i * current P Q v 0 i) + f x
  refine ⟨r, ?_⟩
  unfold kernel
  refine le_trans ?_ (ENNReal.le_tsum 0)
  refine le_trans ?_ (ENNReal.le_tsum v)
  have hs : simplex Q 0 = Set.univ := by ext ts; simp [simplex, StrictMono]
  have hw (ts : Fin 0 → ℝ) : weight P 0 b f Q (fun _ => Letter.e) (fun _ => Letter.e) [] ts v =
      er (Real.exp r) := by
    simp [weight, allActs, chron, run, empty_occ, r, x]
  rw [hs, Measure.restrict_univ]
  simp only [hw, lintegral_const]
  simp [volume_pi]

lemma open_real (h : Fixed S str cμ Φ) {b : V3_D} (hb : n3 b ≤ 1) (m : ℕ) :
    ((openSup S str (cubeBox m) b).toReal : EReal) = openSup S str (cubeBox m) b := by
  have hi : openSup S str (cubeBox m) b ≤ ((KQ.Kb S.P.τ cμ * (cubeBox m).vol : ℝ) : EReal) := by
    unfold openSup
    exact iSup₂_le fun lam _ => K.up_iff.2 (KQ.crude h.sup h.mu h.nu hb (cube_long m) lam)
  obtain ⟨r, hr⟩ := empty_lower S.P (cubeBox m) b (PhiOn S.Φ (cubeBox m) .open_)
  let lam : Record := ⟨fun _ => Letter.e, fun _ => Letter.e, []⟩
  have he : Unrestricted str (cubeBox m) lam := by simp [Unrestricted, lam]
  have lo : (r : EReal) ≤ openSup S str (cubeBox m) b :=
    le_iSup₂_of_le lam he (KQ.low_iff.2 hr)
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hi)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) lo)

def side (D : ℝ) (j : ℕ) : ℝ := (b₀ : ℝ) * dIdx D j

def val (S : State) (str D : ℝ) (j : ℕ) (z : V3_D) : ℝ :=
  let a := aR S.P D
  let Q := Qj D j
  ((openSup S str Q (a • z)).toReal - S.P.p * Q.vol) / (a ^ 2 * Q.vol)

def total (S : State) (D : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  let a := aR S.P D
  let Q := Qj D j
  S.P.p * Q.vol + a ^ 2 * Q.vol * x

variable {D : ℝ} {z : V3_D} {j : ℕ} {U : ℝ}

lemma a_pos (h : 0 < D) (P : Params) : 0 < aR P D := Real.rpow_pos_of_pos h _

lemma val_eq (h : Fixed S str cμ Φ) (hD : 0 < D) (hb : n3 (aR S.P D • z) ≤ 1) (j : ℕ) :
    openSup S str (Qj D j) (aR S.P D • z) =
      ((total S D j (val S str D j z) : ℝ) : EReal) := by
  have hc : 0 < (Qj D j).vol := cube_pos _
  have a := a_pos hD S.P
  unfold total val
  dsimp only
  rw [mul_div_cancel₀ _ (show aR S.P D ^ 2 * (Qj D j).vol ≠ 0 by positivity), add_sub_cancel]
  exact (open_real h hb _).symm

lemma total_le (S : State) (hD : 0 < D) (j : ℕ) {u v : ℝ} :
    total S D j u ≤ total S D j v ↔ u ≤ v := by
  have hc : 0 < (Qj D j).vol := cube_pos _
  have a := a_pos hD S.P
  unfold total
  dsimp only
  exact (add_le_add_iff_left _).trans (mul_le_mul_iff_right₀ (by positivity))

lemma val_le_iff (h : Fixed S str cμ Φ) (hD : 0 < D) (hb : n3 (aR S.P D • z) ≤ 1) (j : ℕ) :
    val S str D j z ≤ U ↔ openSup S str (Qj D j) (aR S.P D • z) ≤ ((total S D j U : ℝ) : EReal) := by
  rw [val_eq h hD hb, EReal.coe_le_coe_iff, total_le S hD]

lemma tilt_small {P : Params} (hp : ExpOk P) (z : V3_D) :
    ∀ᶠ D : ℝ in atTop, n3 (aR P D • z) ≤ 1 := by
  have hm := (FH.T.U.side_ev (K := 0) hp.γhalf one_pos 1 z (hp.θpos.trans hp.θγ))
  exact hm.mono (fun _ h => h.2.2.2.2)

/-- The limit in normalized real variables is the density definition of D. -/
theorem to_dens {C : ℕ → Case} {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}
    (hD : ∀ n, 0 < (C n).D) (f : ∀ n, Fixed (st (C n)) str cμ ((C n).Φ))
    (hb : ∀ z, ∀ᶠ n in atTop, n3 (aR (C n).P (C n).D • z) ≤ 1)
    (lim : ∀ j ≥ 6, ∀ z, Tendsto (fun n => val (st (C n)) str (C n).D j z) atTop (𝓝 (g j z)))
    (l : ∀ z, Tendsto (fun j => g j z) atTop (𝓝 (q z))) : DensC str C g q := by
  refine ⟨⟨6, fun j hj z ε he => ?_⟩, l⟩
  filter_upwards [hb z, (lim j hj z).eventually (lt_mem_nhds (show g j z - ε < g j z by linarith)),
    (lim j hj z).eventually (gt_mem_nhds (show g j z < g j z + ε by linarith))] with n ht h1 h2
  have e := val_eq (f n) (hD n) (z := z) ht j
  exact ⟨(EReal.coe_le_coe_iff.2 ((total_le _ (hD n) j).2 h1.le)).trans e.ge,
    e.le.trans (EReal.coe_le_coe_iff.2 ((total_le _ (hD n) j).2 h2.le))⟩

end FH.R8.Q
#print axioms FH.R8.Q.to_dens
