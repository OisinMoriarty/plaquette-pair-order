/-
FH.PH_Th: **the factor `Θ_u` of Lemma A.11** on marked configurations: `ThU u ω = exp(u ∫_0^β ∑_{x failed} S_x)` (exchange units; `β = τJ`, rescaled time).
`sp_const`: "`S_ω` is constant in time" for a valid configuration all of whose vertices have a nonzero entry; `ThU_one`: item 1 (the footprint misses a slab: `Θ_u = 1`), which gives item 3; `ThU_le`: item 2, `Θ_u ≤ e^{gT_f/(16t)}` for `|u| ≤ u_*`;
`ThU_fam`: "it factorises over components". No axioms, no `sorry`.
-/
import FH.PH_Spin
import FH.PE_Sgn
import FH.PE_C3S
open MeasureTheory FH.C FH.AR FH.HI FH.PA FH.PB FHG FH.PE
set_option linter.all false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PH
section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
/-- `∑_{x failed} S_x` -/
def spS' (η : Sl d → Option b.Λ) : ℝ := ∑ x, (η x).elim 0 fun l => (spL b l : ℝ)
/-- `∫_0^J S_ω` -/
def Iu (ω : (𝐘).Ω) : ℝ := ∫ t in (0:ℝ)..J, spS' b d (stt ω t)
/-- **`Θ_u`** -/
def ThU (u : ℝ) (ω : (𝐘).Ω) : ℝ := Real.exp (D.τ * u * Iu b ε hor d J ω)
lemma Iu_meas : Measurable (Iu b ε hor d J) := int_meas (Y := 𝐘) (Nat.cast_nonneg J) (spS' b d)
lemma ThU_meas (u : ℝ) : Measurable (ThU b ε hor d J u) := Real.measurable_exp.comp ((Iu_meas b ε hor d J).const_mul _)
lemma sp_mask (hD : D.Good) (l : b.Λ) : ((mask (Y := 𝐘) l).elim 0 fun l => (spL b l : ℝ)) = spL b l := by
  unfold mask; split_ifs with h
  · have := sp_lab b hD (show b.succ l = true from h); rw [this]; simp
  · rfl
/-- "At a vertex the total over `X` is preserved" -/
theorem sp_const (hD : D.Good) {ω : (𝐘).Ω} (v : Valid true ω) (hn : ∀ k, sit b (FHG.tor d) ((ω.1.2.1 k).1.mat D ε hor) (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1 ≠ 0) :
    ∀ k : ℕ, spS' b d (stk ω.1.2.1 ω.1.2.2 k) = spS' b d ω.1.2.2
  | 0 => rfl
  | k+1 => by
    rw [← sp_const hD v hn k]
    by_cases h : k < ω.1.1
    swap
    · congr 1; funext x; exact dif_neg h
    have e : ∑ x, (spL b ((ω.1.2.1 ⟨k, h⟩).2.2 x) : ℝ) = ∑ x, (spL b ((ω.1.2.1 ⟨k, h⟩).2.1 x) : ℝ) := by exact_mod_cast let_sp b hD ε hor _ (hn ⟨k, h⟩)
    have off := v.off ⟨k, h⟩; have inp := v.inp ⟨k, h⟩
    have z : spL b (𝐘).e = 0 := sp_lab b hD (𝐘).he
    have a : ∀ x, ((stk ω.1.2.1 ω.1.2.2 (k+1) x).elim 0 fun l => (spL b l : ℝ)) - ((stk ω.1.2.1 ω.1.2.2 k x).elim 0 fun l => (spL b l : ℝ)) = spL b ((ω.1.2.1 ⟨k, h⟩).2.2 x) - spL b ((ω.1.2.1 ⟨k, h⟩).2.1 x) := fun x => by
      by_cases hx : x ∈ (𝐘).X (ω.1.2.1 ⟨k, h⟩).1
      · have s : stk ω.1.2.1 ω.1.2.2 (k+1) x = mask ((ω.1.2.1 ⟨k, h⟩).2.2 x) := (dif_pos h).trans (if_pos hx)
        rw [s, inp x hx, sp_mask b ε hor d hD, sp_mask b ε hor d hD]
      · have s : stk ω.1.2.1 ω.1.2.2 (k+1) x = stk ω.1.2.1 ω.1.2.2 k x := (dif_pos h).trans (if_neg hx)
        rw [s, (off x hx).1, (off x hx).2]; ring
    have := Finset.sum_congr (rfl : (Finset.univ : Finset (Sl d)) = Finset.univ) fun x _ => a x
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at this
    exact sub_eq_zero.1 (this.trans (sub_eq_zero.2 e))
/-- **item 1**: the footprint has fewer cells than there are slabs, so it misses one, and `Θ_u = 1` -/
theorem ThU_one (hD : D.Good) {ω : (𝐘).Ω} (v : Valid true ω) (hn : ∀ k, sit b (FHG.tor d) ((ω.1.2.1 k).1.mat D ε hor) (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1 ≠ 0)
    {Z : Finset (Sl d × Fin J)} (hZ : foot 1 J ω ⊆ Z) (hc : Z.card < J) (u : ℝ) : ThU b ε hor d J u ω = 1 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin J, ∀ x, (x, j) ∉ Z := by
    by_contra c; push_neg at c
    have : (Finset.univ : Finset (Fin J)) ⊆ Z.image Prod.snd := fun j _ => by obtain ⟨x, hx⟩ := c j; exact Finset.mem_image.2 ⟨_, hx, rfl⟩
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at this; omega
  have z : ∀ x, volume (Fset 1 ω x j) = 0 := fun x => by
    by_contra c
    exact hj x (hZ (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr (pos_iff_ne_zero.2 c)⟩))
  have z2 : volume (⋃ x, Fset 1 ω x j) = 0 := measure_iUnion_null z
  obtain ⟨t, ht, hn'⟩ : ∃ t ∈ slabS 1 (j : ℕ), ∀ x, stt ω t x = none := by
    by_contra c; push_neg at c
    have : slabS 1 (j : ℕ) ⊆ ⋃ x, Fset 1 ω x j := fun t ht => by obtain ⟨x, hx⟩ := c t ht; exact Set.mem_iUnion.2 ⟨x, ht, hx⟩
    have := measure_mono (μ := volume) this
    rw [z2] at this; unfold slabS at this; rw [Real.volume_Ico] at this
    have h1 : ((j:ℕ):ℝ) * 1 + 0 < ((j:ℕ) + 1) * 1 := by linarith
    simp at this
  have e : ∀ s, spS' b d (stt ω s) = 0 := fun s => by
    have a := sp_const b ε hor d hD v hn (Nt ω.2 s); have c := sp_const b ε hor d hD v hn (Nt ω.2 t)
    have : spS' b d (stt ω t) = 0 := by unfold spS'; exact Finset.sum_eq_zero fun x _ => by rw [hn' x]; rfl
    exact a.trans (c.symm.trans this)
  unfold ThU Iu; simp only [e]; simp
/-- **item 2** -/
theorem ThU_le (hτ : 0 < D.τ) (hg : 0 ≤ D.g) (hε : 0 < ε) {u : ℝ} (hu : |u| ≤ uStar D ε) (ω : (𝐘).Ω) : ThU b ε hor d J u ω ≤ Real.exp (gtF D ε * Tfail (J * 1) ω / 16) := by
  have T0 := Tfail_nonneg (Y := 𝐘) (β := J*1) (by positivity) ω
  have I : |Iu b ε hor d J ω| ≤ 8 * Tfail (J * 1) ω := by
    unfold Iu Tfail; rw [mul_one, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs (Nat.cast_nonneg J)).trans ?_
    have i1 := FH.PC.A8.nf_ii (Y := 𝐘) ω.1.2.1 ω.1.2.2 ω.2 (fun η => |spS' b d η|) 0 J
    have i2 := FH.PC.A8.nf_ii (Y := 𝐘) ω.1.2.1 ω.1.2.2 ω.2 (fun η => 8 * ((Finset.univ.filter fun x => η x ≠ none).card : ℝ)) 0 J
    refine intervalIntegral.integral_mono_on (Nat.cast_nonneg J) i1 i2 fun t _ => ?_
    unfold spS'
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    show |((stt ω t x).elim 0 fun l => (spL b l : ℝ))| ≤ 8 * (if stt ω t x ≠ none then (1:ℝ) else 0)
    cases h : stt ω t x with
    | none => simp
    | some l => simp only [Option.elim]; simpa using sp_le b l
  unfold ThU; refine Real.exp_le_exp.2 ?_
  calc D.τ * u * Iu b ε hor d J ω ≤ |D.τ * u * Iu b ε hor d J ω| := le_abs_self _
    _ = D.τ * |u| * |Iu b ε hor d J ω| := by rw [abs_mul, abs_mul, abs_of_pos hτ]
    _ ≤ D.τ * uStar D ε * (8 * Tfail (J * 1) ω) := by
      have : 0 ≤ uStar D ε := (abs_nonneg _).trans hu
      gcongr
    _ = _ := by unfold uStar gtF; field_simp; ring
variable {N : ℕ} {Z : Fin N → Finset (Sl d × Fin J)}
/-- **"which factorises over components"** -/
theorem ThU_fam (hZ : Apt (nbS d) Z) (u : ℝ) {ω : OQ (Ysy b ε hor d) N} (h : ω ∈ GG (nbS d) Z) : ThU b ε hor d J u (be ω) = ∏ i, ThU b ε hor d J u (al ω i) := by
  have hJ : 0 < J := NeZero.pos J
  have ex : ∀ F : b.Λ → ℝ, (∫ t in (0:ℝ)..J, ∑ x, (stt (be ω) t x).elim 0 F) = ∑ i, ∫ t in (0:ℝ)..J, ∑ x, (stt (al ω i) t x).elim 0 F := fun F => by
    rw [← intervalIntegral.integral_finset_sum fun i _ => stt_int b ε hor d (al ω i) F 0 J]
    refine intervalIntegral.integral_congr_ae ?_
    have z : ∀ᵐ t : ℝ, t ≠ J := by rw [ae_iff]; simp
    filter_upwards [z] with t ht hI
    rw [Set.uIoc_of_le (Nat.cast_nonneg J)] at hI
    exact sum_fam hJ hZ h F hI.1.le (lt_of_le_of_ne hI.2 ht)
  have ex : Iu b ε hor d J (be ω) = ∑ i, Iu b ε hor d J (al ω i) := ex fun l => (spL b l : ℝ)
  unfold ThU; rw [ex, Finset.mul_sum, Real.exp_sum]
end
end FH.PH
#print axioms FH.PH.ThU_one
#print axioms FH.PH.ThU_le
#print axioms FH.PH.ThU_fam
