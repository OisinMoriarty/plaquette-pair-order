/-
FH.B86D_MarkRot. (H13) for every time cell: an integral rotation of the clock moves the marked cell away from the seam.
-/
import FH.B86D_MarkExp
import FH.TT_HNu
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.B86D
open Classical FH.HI FH.P FH.PA FH.PB FH.AR FH.CT FH.CY.GT
variable {D : Local} (hD : D.Good) (b : SBas D)

/-- the identity of the sites -/
def still (d : ℕ) : Board d := ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- the mark: one leg per unit of degree -/
def mk1 (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) (v : (Ysy b ε hor d).V) : ℝ≥0∞ := ((1 + (Ysy b ε hor d).deg v.1 : ℕ) : ℝ≥0∞)

theorem mk1_le (ε : ℝ) (hor : Bool) (d : ℕ) (v : (Ysy b ε hor d).V) : mk1 b ε hor d v ≤ (3 ^ (Ysy b ε hor d).deg v.1 : ℕ) := by
  have : ∀ n : ℕ, 1 + n ≤ 3 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  exact Nat.cast_le.2 (this _)

include hD in
/-- **(H13)** -/
theorem mark_cell : ∃ c : ℝ, 0 < c ∧ ∀ κ Λ m₀ : ℝ, 0 ≤ κ → 0 ≤ Λ → 0 ≤ m₀ → ∀ ε, 0 < ε → ε ≤ c * Real.exp (-(6 * Λ + 66 * κ)) / (1 + m₀) →
    ∀ (P : Params), |P.τ * P.μ| ≤ m₀ → ∀ (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], Even d → 4 ≤ d → 2 ≤ J →
    ∀ Z : Finset (Sl d × Fin J), Z.Nonempty → ∀ k < J, ∀ I : Set ℝ, MeasurableSet I → I ⊆ Set.Icc (k:ℝ) (k+1) →
      ∫⁻ ω, ENNReal.ofReal (FH.AR.tilt κ 18 1 (gtF D ε) J Z ω) * marks I (mk1 b ε hor d) ω ∂(nu (Ysy b ε hor d) (P.τ * P.μ) 1 J Z) ≤
        ENNReal.ofReal (4 * Z.card * Real.exp (-(Λ * Z.card))) * volume I := by
  obtain ⟨c₁, c0, h⟩ := mark_exp hD b
  refine ⟨c₁, c0, ?_⟩
  intro κ Λ m₀ hκ hΛ hm ε e0 he P hP hor d J _ _ hd h4 hJ Z hZ k hk I₁ hI₁ hIk₁
  let I : Set ℝ := I₁ ∩ Set.Ico (k:ℝ) (k+1)
  have hI : MeasurableSet I := hI₁.inter measurableSet_Ico
  have hIk : I ⊆ Set.Ico (k:ℝ) (k+1) := Set.inter_subset_right
  -- the rotation
  let z : ℝ := (k:ℝ) - 1
  let I' : Set ℝ := (fun r => r + z) ⁻¹' I
  have mI' : MeasurableSet I' := (measurable_id.add_const z) hI
  have vI : volume I' = volume I := measure_preimage_add_right volume z I
  have h1I : ∀ r ∈ I', 1 ≤ r := fun r hr => by have := (hIk hr).1; simp only [z] at this; linarith
  obtain ⟨c, hc⟩ : ∃ c : Fin (J+1), ∀ t ∈ I, turn c t ∈ I' := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · refine ⟨⟨J-1, by omega⟩, fun t ht => ?_⟩
      have h2 := (hIk ht).2
      have e1 : ((J - 1 : ℕ) : ℝ) = J - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ J)]; ring
      have e2 : t < ((J-1 : ℕ) : ℝ) := by
        rw [e1]; have : (2:ℝ) ≤ J := by exact_mod_cast hJ
        rw [h0] at h2; push_cast at h2; linarith
      have e3 : (J - (J-1) : ℕ) = 1 := by omega
      have : turn (⟨J-1, by omega⟩ : Fin (J+1)) t = t + 1 := by
        unfold turn other; dsimp only; rw [if_pos e2, e3]; simp
      rw [this]; show t + 1 + z ∈ I
      have : t + 1 + z = t := by simp only [z, h0]; push_cast; ring
      rwa [this]
    · refine ⟨⟨k-1, by omega⟩, fun t ht => ?_⟩
      have h2 := (hIk ht).1
      have e1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
      have : turn (⟨k-1, by omega⟩ : Fin (J+1)) t = t - (k-1) := by
        unfold turn; dsimp only; rw [if_neg (by rw [e1]; linarith), e1]
      rw [this]; show t - (k-1) + z ∈ I
      have : t - (k-1) + z = t := by simp only [z]; ring
      rwa [this]
  let a := still d
  have cd : (a.image c Z).card = Z.card := Finset.card_map _
  have key := h κ Λ m₀ hκ hΛ hm ε e0 he P hP hor d J hd h4 (a.image c Z) (Finset.card_pos.1 (by rw [cd]; exact Finset.card_pos.2 hZ))
    (mk1 b ε hor d) (mk1_le b ε hor d) I' mI' h1I
  rw [cd, vI] at key
  refine le_trans ?_ (key.trans (mul_le_mul_left' (measure_mono Set.inter_subset_left) _))
  have mG : Measurable fun ω => ENNReal.ofReal (FH.AR.tilt κ 18 1 (gtF D ε) J (a.image c Z) ω) * marks I' (mk1 b ε hor d) ω :=
    (tilt_meas zero_le_one).ennreal_ofReal.mul (marks_meas mI' _)
  rw [← a.nu_map (b:=b) (ε:=ε) (hor:=hor) hD, lintegral_map mG (a.meas c)]
  refine lintegral_mono_ae ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  filter_upwards [retained_ae] with ω hw
  have o : Orbit a c ω (a.transport c ω) := ⟨hw.1,hw.2.2,rfl⟩
  rw [o.tilt_eq hD _ _ _ Z]
  refine mul_le_mul_left' ?_ _
  obtain ⟨q, hq⟩ := o.matching hD
  unfold marks
  rw [← Equiv.sum_comp q]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨h1, h2⟩ := hq i
  have e : mk1 b ε hor d ((a.transport c ω).1.2.1 (q i)) = mk1 b ε hor d (ω.1.2.1 i) := by
    have : (Ysy b ε hor d).deg ((a.transport c ω).1.2.1 (q i)).1 = (Ysy b ε hor d).deg (ω.1.2.1 i).1 := by
      rw [h2.letter]; exact a.route.deg _
    unfold mk1; rw [this]
  rw [e]
  refine mul_le_mul_right' ?_ _
  by_cases hi : ω.2 i ∈ I₁
  · have hi' : ω.2 i ∈ I := ⟨hi, (hIk₁ hi).1, lt_of_le_of_ne (hIk₁ hi).2 (by have := (hw.2.2.2 i).neq (k+1); push_cast at this; exact this)⟩
    rw [Set.indicator_of_mem hi, Set.indicator_of_mem (by rw [h1]; exact hc _ hi')]; exact le_rfl
  · rw [Set.indicator_of_notMem hi]; exact zero_le _

#print axioms mark_cell
end FH.B86D
