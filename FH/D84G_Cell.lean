import FH.D84G_H16
import FH.D84P_ABC

/-! H.10(a–d) at one point and cell. Choose C from the microscopic probe
budget and a prescribed support coefficient. Choose the common output
coefficient only after fixing the input H.9 parameters, still before R₀. -/
open MeasureTheory FH.HI
noncomputable section
namespace FH.HR.D84G

variable {L : ℕ} [NeZero L] {Q : Path L} {F : Link L → ℕ → ℝ → Q.Ω → ℝ}
  {k : ℕ} {M C S Cs B cs νt δ₀ R₀ η : ℝ}

/-- H.10 with the quantifiers at one cell, matching HR_Path literally
after unfolding the three lower-level clauses. -/
def Cell (Q : Path L) (k : ℕ) (C B cs νt δ₀ R₀ η : ℝ) : Prop :=
  Mean Q k C ∧ Counts Q k C η B cs νt δ₀ R₀ ∧
    ∀ F, (F = Q.A ∨ F = Q.C) → Signed Q F k C η ∧
      ∀ (w : Link L → ℝ) (ρ : ℝ), 1 ≤ ρ → ρ ≤ C * L →
        ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ C * ρ^2 →
        Q.SupL2 (fun s t ω => Q.X F w k s t ω)
          (B * Real.log (2 + ρ) ^ (1 + 4/νt) * Real.sqrt (∑ i, w i^2))

/-- Choose C independently of the two H.9 constants and the law. -/
def microscopic (M S : ℝ) : ℝ := max 100 (max S (13*M))

/-- One coefficient B usable for both (b) and (d). -/
def common (C Cs cs νt : ℝ) : ℝ := max Cs (price C C Cs cs νt)

theorem eta_one (hη : η ≤ (Nn L ^ 40)⁻¹) : η ≤ 1 := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
  have hn : 1 ≤ Nn L := one_le_pow₀ hl
  exact hη.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hn))

/-- Increasing the coefficient of varpi affects only (b). The positivity
of the mesh follows from the partition, even with repeated endpoints. -/
theorem Counts.enlarge (h : Counts Q k C η Cs cs νt δ₀ R₀) (hC : 0 ≤ C) (hb : Cs ≤ B) :
    Counts Q k C η B cs νt δ₀ R₀ := by
  intro w n τ δ hw hδ p
  refine (h w n τ δ hw hδ p).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (D84C.varpi_mono_Cs hb (D84P.mesh_pos p).le)) le_rfl) hC)
    (sq_nonneg _)

/-- The maximal conclusion alone from the primitive local tests. One
may prescribe the support coefficient S independently of M. -/
theorem H16_of_probes (hQ : Q.Wf) (hF : F = Q.A ∨ F = Q.C)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt)
    (hη₀ : 0 ≤ η) (hη : η ≤ (Nn L ^ 40)⁻¹) (hd : δ₀ ≤ 1)
    (hmod : Modulus Q k Cs cs νt δ₀ R₀) (hp : D84P.Probes Q k M η δ₀)
    (w : Link L → ℝ) (ρ : ℝ) (hρ : 1 ≤ ρ)
    (hw : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ S * ρ^2) :
    Q.SupL2 (fun s t ω => Q.X F w k s t ω)
      (price (13*M) S Cs cs νt * Real.log (2 + ρ) ^ (1 + 4/νt) * Real.sqrt (∑ i, w i^2)) := by
  obtain ⟨_, hb, hc, hi⟩ := D84P.abc_of hQ hM hη₀ (eta_one hη) hd le_rfl hmod hp
  exact H16 hQ hF (by positivity) hS hCs hcs hν hη hmod hb (hc F hF) hi w ρ hρ hw

/-- All four estimates for a given microscopic coefficient C. The H.9
constant enters (H16) before it is enlarged in (b). -/
theorem cell (hQ : Q.Wf) (hM : 0 ≤ M) (hC : 13*M ≤ C)
    (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt)
    (hη₀ : 0 ≤ η) (hη : η ≤ (Nn L ^ 40)⁻¹) (hd : δ₀ ≤ 1)
    (hmod : Modulus Q k Cs cs νt δ₀ R₀) (hp : D84P.Probes Q k M η δ₀)
    (hB : common C Cs cs νt ≤ B) : Cell Q k C B cs νt δ₀ R₀ η := by
  have hC₀ : 0 ≤ C := (by positivity : 0 ≤ 13*M).trans hC
  obtain ⟨ha, hb, hc, hi⟩ := D84P.abc_of hQ hM hη₀ (eta_one hη) hd hC hmod hp
  obtain ⟨hb₁, hb₂⟩ := max_le_iff.mp hB
  refine ⟨ha, hb.enlarge hC₀ hb₁, fun F hF => ⟨hc F hF, ?_⟩⟩
  intro w ρ hρ _ hw
  have hl := zero_le_one.trans (D84C.one_le_log hρ)
  exact sup_mono (H16 hQ hF hC₀ hC₀ hCs hcs hν hη hmod hb (hc F hF) hi w ρ hρ hw)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb₂ (Real.rpow_nonneg hl _)) (Real.sqrt_nonneg _))

/-- A concrete simultaneous choice for every prescribed finite S. -/
theorem cell_at (S : ℝ) (hQ : Q.Wf) (hM : 0 ≤ M)
    (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt)
    (hη₀ : 0 ≤ η) (hη : η ≤ (Nn L ^ 40)⁻¹) (hd : δ₀ ≤ 1)
    (hmod : Modulus Q k Cs cs νt δ₀ R₀) (hp : D84P.Probes Q k M η δ₀) :
    let C := microscopic M S
    let B := common C Cs cs νt
    100 ≤ C ∧ S ≤ C ∧ Cs ≤ B ∧ Cell Q k C B cs νt δ₀ R₀ η :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), le_max_left _ _,
    cell hQ hM ((le_max_right _ _).trans (le_max_right _ _))
      hCs hcs hν hη₀ hη hd hmod hp le_rfl⟩

#print axioms eta_one
#print axioms Counts.enlarge
#print axioms H16_of_probes
#print axioms cell
#print axioms cell_at

end FH.HR.D84G
