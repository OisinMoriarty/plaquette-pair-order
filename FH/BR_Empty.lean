/-
FH.BR_Empty: independent read of Part B (the working text.md). Defects of the ENCODING found by small consequences, with proofs.
(1) `PotOkB` does not bound the term with empty support; in the open convention `Q.inside ∅` holds, so `Φ_∅` multiplies the open
kernel by an arbitrary constant. `B_8`, `B_16` are therefore FALSE as encoded. Corrected class: `PotOkR`.
(2) `RankOk` lets the rank rule read data outside the cube. Corrected: `RankLoc`; existence proved.
The text is not affected (B.D5: `X` is a set of cells that "contains everything Φ_X reads"; B.D3: "rank the crossing edges of this cube, and only these").
-/
import FH.B_Rank
import FH.B_Count
import FH.B_Fin
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.BR
open FH FH.B FH.Fin Classical

/-- `PotOkB` plus: no term with empty support. -/
structure PotOkR (ε₀ : ℝ) (Φ : MPot) : Prop extends PotOkB ε₀ Φ where
  empty : ∀ h m, Φ ∅ h m = 0

/-- the potential with one constant term, on the empty set -/
def PhiE (c : ℝ) : MPot := fun X _ _ => if X = ∅ then c else 0

theorem PhiE_ok (c : ℝ) : PotOkB 0 (PhiE c) where
  reads := fun _ _ _ _ _ _ _ => rfl
  conn := fun X h _ _ => by
    unfold PhiE; rw [if_neg]; rintro rfl; exact h (by intro z hz; simp at hz)
  norm := ⟨fun X => if X = ∅ then |c| else 0, fun X _ _ => by unfold PhiE; by_cases h : X = ∅ <;> simp [h], fun z S hS => by
    rw [Finset.sum_eq_zero]
    intro X hX; have : X ≠ ∅ := by rintro rfl; simpa using hS _ hX
    simp [this]⟩
  small := zero_le_one
  periods := fun a j X h m _ _ => by unfold PhiE shiftCells; simp
  nopin := fun X h m ⟨a, _, _, u, _, z, hz, _⟩ => by unfold PhiE; rw [if_neg]; rintro rfl; simp at hz
  meas := fun X w m pres n ev => measurable_const

def ph0 : Phase := ⟨(0, 0), false, false, false⟩
/-- the cube of side 1: `L = 0`, no site -/
def Q1 : Box := ⟨0, 0, 0, 0, 0, 1, 1, ph0, one_pos⟩
def lam0 : Record := ⟨fun _ => .e, fun _ => .e, []⟩
def P0 : Params := ⟨1, 0, 1, 0, 2 / 5, 1 / 1000, 9 / 10, 3 / 10, 1 / 2, 0, 1, 1, 256, 256, one_pos⟩

theorem Q1_cube : Q1.IsCube := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩ <;> norm_num [Q1, ph0, b₀]
theorem Q1_sites : Q1.sites = ∅ := by simp [Box.sites, Q1]
theorem empty_ok (R : Node → Prop) : GraphOk R Graph.empty := by
  constructor <;> simp [Graph.empty]
theorem empty_crossing (Q : Box) : Graph.empty.crossing Q = ∅ := by simp [Graph.crossing, Graph.empty]
theorem empty_full (Q : Box) : Graph.empty.full Q = ∅ := by simp [Graph.full, Graph.empty]
theorem lam0_caps (rk : RankRule) (Q : Box) : CapsMatch rk Q Graph.empty lam0 := by
  refine ⟨rfl, ?_⟩
  simp [Record.caps, lam0, capsOf, empty_crossing]
theorem lam0_wall (rk : RankRule) (Q : Box) : Wall rk Q lam0 Graph.empty .open_ :=
  ⟨by intro a ha; simp [lam0] at ha, empty_ok _, lam0_caps rk Q, trivial⟩
theorem lam0_net (Q : Box) : netCount Q lam0 = 0 := by simp [netCount, lam0, sumDn]

theorem PhiE_on (c : ℝ) (Q : Box) (m : Marks) (h : History) : B.PhiOn (PhiE c) Q .open_ m h = c := by
  unfold B.PhiOn PhiE
  rw [tsum_eq_single ∅]
  · simp [Box.inside]
  · intro X hX; simp [hX]

/-- the kernel of the siteless cube is at least `e^c` -/
theorem Z_big (c : ℝ) : er (Real.exp c) ≤ ZG P0 0 0 (PhiE c) .open_ Q1 lam0 Graph.empty fun _ => 1 := by
  have h0 : Graph.empty.nSrc Q1 = 0 := by simp [Graph.nSrc, Graph.nodesIn, Graph.empty]
  have h1 : Graph.empty.edgeX Q1 0 = 0 := by simp [Graph.edgeX, empty_full]
  have hp : presG Q1 lam0 Graph.empty = [] := by simp [presG, lam0, Graph.nodesIn, Graph.empty]
  unfold ZG
  rw [h0, h1, hp]
  simp only [pow_zero, Real.exp_zero, mul_one, er, ENNReal.ofReal_one, one_mul]
  unfold kernelF
  refine le_trans ?_ (ENNReal.le_tsum 0)
  refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → FreeEvent))
  have hs : simplex Q1 0 = Set.univ := by
    ext ts; simp only [simplex, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  rw [hs, Measure.restrict_univ, volume_pi, Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → ℝ), lintegral_dirac]
  unfold weight
  simp only [mul_one]
  rw [if_pos]
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, PhiE_on, P0]
    simp
  · refine ⟨fun i => i.elim0, lam0.wlo, ?_, by simp [Q1_sites]⟩
    simp [allActs, chron, run]

theorem rate_zero (ev : FreeEvent) (b : Fin 3 → ℝ) : okRate P0 b Q1 ev = 0 := by
  unfold okRate; rw [if_neg]
  cases ev <;> simp [FreeEvent.ok, Q1_sites]

theorem E_small (b : Fin 3 → ℝ) : EPi P0 b Q1 (fun _ => 1) ≤ 1 := by
  unfold EPi
  have ht : totRate P0 b Q1 = 0 := by unfold totRate; simp [rate_zero]
  rw [ht, zero_mul, neg_zero, Real.exp_zero, er, ENNReal.ofReal_one, one_mul, tsum_eq_single 0]
  · rw [tsum_eq_single (Fin.elim0 : Fin 0 → FreeEvent)]
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_mul, lintegral_one, Measure.restrict_apply_univ]
      refine (measure_mono (Set.subset_univ _)).trans ?_
      rw [volume_pi, Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → ℝ)]; simp
    · intro ev h; exact absurd (Subsingleton.elim _ _) h
  · intro n hn
    rw [ENNReal.tsum_eq_zero]; intro ev
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Finset.prod_eq_zero (i := (0 : Fin (k + 1))) (Finset.mem_univ _) (rate_zero _ _)]; simp

theorem stand0 : Stand 0 P0 := by unfold Stand P0; norm_num
theorem n3_zero : n3 0 = 0 := by simp [n3]
theorem vol0 : Q1.vol = 0 := by simp [Box.vol, Q1]

/-- **`B_8` as encoded is false**, for every rank rule: take `Φ_∅ = 1` and the cube of side 1 with no site, open exterior. -/
theorem not_B_8 (rk : RankRule) : ¬ B_8 rk := by
  intro h
  obtain ⟨C, hC⟩ := h P0 0
  have := ((hC P0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ stand0 0 0 (PhiE 1) Q1 lam0 Graph.empty .open_ le_rfl zero_le_one
    (by rw [n3_zero]; norm_num) (PhiE_ok 1) le_rfl Q1_cube (empty_ok _) trivial (by intro a ha; simp [lam0] at ha)).2 (fun _ => 1)
    fun n ev => measurable_const).2
  rw [vol0, n3_zero, empty_full] at this
  simp only [mul_zero, Finset.card_empty, Nat.cast_zero, add_zero, Real.exp_zero, er, ENNReal.ofReal_one, one_mul] at this
  have h2 := (Z_big 1).trans (this.trans (E_small 0))
  rw [er, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h2
  linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]

/-- **`B_16` as encoded is false**, for the same reason. -/
theorem not_B_16 (rk : RankRule) : ¬ B_16 rk := by
  intro h
  obtain ⟨C, hC⟩ := h P0 0
  have := hC P0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ stand0 ⊤ 0 0 1 0 (PhiE 1) Q1 lam0 Graph.empty .open_ [] le_rfl zero_le_one
    (by rw [n3_zero]; norm_num) (PhiE_ok 1) le_rfl Q1_cube le_rfl (lam0_wall rk Q1) (fun _ => lam0_net _)
    ⟨by simp, by simp, by simp, by simp, by simp⟩ (by simp [empty_full])
  rw [lam0_net, vol0, empty_full] at this
  simp only [gPow, if_true, one_mul, Zw, empty_full, Finset.sum_empty, List.map_nil, List.sum_nil, neg_zero, add_zero, Real.exp_zero,
    er, ENNReal.ofReal_one, List.prod_nil, mul_zero, Finset.card_empty, Nat.cast_zero, sub_zero, mul_one] at this
  have h2 := (Z_big 1).trans this
  rw [er, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h2
  linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]

#print axioms not_B_8
#print axioms not_B_16
end FH.BR
