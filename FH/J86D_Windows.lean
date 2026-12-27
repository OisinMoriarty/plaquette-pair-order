/-
Item 6 with evaluation in adjacent time cells. The density clock may be
selected from a finite window after seeing the history and the labels.
Both legs share their clocks with the opposite current, up to such shifts.
-/
import FH.J86D_Series
import FH.J86E_Windows

open FH.HI FH.J86 MeasureTheory
noncomputable section
namespace FH.J86D

variable {L J : ℕ} {α : Type*} {U : E.Shifts J} {K : Table L J}
    {A δ C D V β R H : ℝ} {B : Book L J α}

/-- Each shift is a permutation, so it may be summed out without a loss J. -/
def pad (U : E.Shifts J) (K : Table L J) : Table L J :=
  fun i v => ∑ σ ∈ U, K i (v.1,σ v.2)

theorem pad_nn (U : E.Shifts J) (h : ∀ i v, 0 ≤ K i v) (i : Hit L J) (v : J86.Cell L J) :
    0 ≤ pad U K i v :=
  Finset.sum_nonneg fun _ _ => h _ _

theorem pad_le (h : ∀ i v, 0 ≤ K i v) (i : Hit L J) (ξ : HI.Site L) {k t : Fin J}
    (ht : E.Included U k t) : K i (ξ,t) ≤ pad U K i (ξ,k) := by
  obtain ⟨σ,hσ,rfl⟩ := ht
  exact Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin J) => K i (ξ,τ k))
    (fun _ _ => h _ _) hσ

variable [NeZero L] {f : Link L → HI.Site L → ℝ}

theorem Rows.pad (h : Rows K A) (U : E.Shifts J) :
    Rows (J86D.pad U K) (U.card * A) := by
  refine ⟨pad_nn U h.nn, ?_⟩
  intro i
  simp only [J86D.pad, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => A) ?_).trans (le_of_eq (by
    rw [Finset.sum_const, nsmul_eq_mul]))
  intro σ _
  let e := Equiv.prodCongr (Equiv.refl (HI.Site L)) σ
  exact (Fintype.sum_equiv e _ (fun v => K i v * weight v.1) (fun _ => rfl)).le.trans (h.bound i)

/-- Distribute across all support labels, reserving the shifts independently
for every choice of spatial displacement. -/
theorem pad_table (B : Book L J α) (U : E.Shifts J) (s : Finset α)
    (f : Link L → HI.Site L → ℝ) (i j : Hit L J) :
    cost (pad U (table B s)) f i j = ∑ a ∈ s, cost (pad U (entry B a)) f i j := by
  have h (v : J86.Cell L J) :
      pad U (table B s) i v = ∑ a ∈ s, pad U (entry B a) i v := Finset.sum_comm
  unfold cost
  simp only [h, Finset.sum_mul]
  exact Finset.sum_comm

def shiftedBudget (B : Book L J α) (U : E.Shifts J) (f : Link L → HI.Site L → ℝ)
    (p : α × α) : ℝ :=
  crossed (pad U (entry B p.1)) (pad U (entry B p.2)) f

theorem shifted_nn (B : Book L J α) (U : E.Shifts J) (f : Link L → HI.Site L → ℝ)
    (p : α × α) : 0 ≤ shiftedBudget B U f p := by
  have hc (a : α) (i j : Hit L J) : 0 ≤ cost (pad U (entry B a)) f i j :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (pad_nn U (entry_nonneg B a) _ _) (abs_nonneg _)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hc _ _ _) (hc _ _ _)

theorem shifted_finite (hb : B.H8 4 δ) (hδ : 0 ≤ δ) (hf : Columns f C) (hC : 0 ≤ C)
    (U : E.Shifts J) (s : Finset (α × α)) :
    ∑ p ∈ s, shiftedBudget B U f p ≤ 128 * C ^ 2 * (U.card : ℝ)^2 * δ^2 * (Nn L * J) := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg (s := s) Finset.subset_product
    (fun _ _ _ => shifted_nn B U f _)).trans ?_
  let S := s.image Prod.fst
  let T := s.image Prod.snd
  have e := crossed_rectangle (fun a => pad U (entry B a)) S T f _ _
    (pad_table B U S f) (pad_table B U T f)
  refine e.le.trans ?_
  exact (((table_rows hb S).pad U).cross ((table_rows hb T).pad U)
    (by positivity) (by positivity) hf hC).trans (le_of_eq (by ring))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : α × α → Ω → Mixed L J}

/-- The expansion may also use the padded entry directly. In particular
there need not be a single shift that works simultaneously for all pairs. -/
structure Shifted (P : Measure Ω) (B : Book L J α) (U : E.Shifts J) (D : ℝ)
    (G : α × α → Ω → Mixed L J) : Prop where
  meas : ∀ p i j y x, AEStronglyMeasurable (fun ω => G p ω i j y x) P
  valid : ∀ᵐ ω ∂P, ∀ p,
    Valid (pad U (entry B p.1)) (pad U (entry B p.2)) D (G p ω)

theorem Sampled.same (h : Sampled P B D G) : Shifted P B (E.same J) D G := by
  have he (K : Table L J) : pad (E.same J) K = K := by
    funext i v
    simp [pad, E.same]
  exact ⟨h.meas, by simpa only [he] using h.valid⟩

theorem Shifted.countable [Countable α]
    (hm : ∀ p i j y x, AEStronglyMeasurable (fun ω => G p ω i j y x) P)
    (hv : ∀ p, ∀ᵐ ω ∂P, Valid (pad U (entry B p.1)) (pad U (entry B p.2)) D (G p ω)) :
    Shifted P B U D G := ⟨hm, ae_all_iff.mpr hv⟩

/-- The two permitted density cells can depend on i,j and the spatial
labels for purposes of bounding the entries, after zero sums are known. -/
theorem valid_shifts {a b : α} {Y : Mixed L J} (hD : 0 ≤ D)
    (hy : ∀ i j x, ZeroLeg (fun y => Y i j y x))
    (hx : ∀ i j y, ZeroLeg (Y i j y))
    (he : ∀ i j ξ ξ', ∃ s t, E.Included U j.2 s ∧ E.Included U i.2 t ∧
      ‖Y i j (i.1.1 + ξ) (j.1.1 + ξ')‖ ≤ D * (entry B a i (ξ,s) * entry B b j (ξ',t))) :
    Valid (pad U (entry B a)) (pad U (entry B b)) D Y := by
  refine ⟨hy,hx,?_⟩
  intro i j ξ ξ'
  obtain ⟨s,t,hs,ht,h⟩ := he i j ξ ξ'
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (pad_le (entry_nonneg B a) i ξ hs) (pad_le (entry_nonneg B b) j ξ' ht)
      (entry_nonneg _ _ _ _) (pad_nn U (entry_nonneg B a) _ _)) hD)

variable [IsProbabilityMeasure P]

theorem Shifted.series (h : Shifted P B U D G) (hb : B.H8 4 δ) (hδ : 0 ≤ δ)
    (hf : Columns f C) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    Series P (fun p ω => contract f (G p ω))
      (D * (128 * C^2 * (U.card : ℝ)^2 * δ^2 * (Nn L * J))) := by
  have hh := shifted_finite hb hδ hf hC U
  have hs : Summable (shiftedBudget B U f) := summable_of_sum_le (shifted_nn B U f) hh
  refine series_of_bound (fun p => D * shiftedBudget B U f p) (hs.mul_left D) ?_
    (fun p => contract_meas f (h.meas p)) ?_
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hs.tsum_le_of_sum_le hh) hD
  · exact h.valid.mono fun _ hh p => (hh p).norm f

theorem Shifted.bound (h : Shifted P B U D G) (hb : B.H8 4 δ) (hδ : 0 ≤ δ)
    (hf : Columns f C) (hC : 0 ≤ C) (hD : 0 ≤ D) (hJ : (J:ℝ) ≤ H * β)
    (hU : (U.card : ℝ) ≤ V) :
    item6 P f G ≤ (128 * D * C^2 * V^2 * H) * δ^2 * (Nn L * β) := by
  have hn : 0 ≤ Nn L := by unfold Nn; positivity
  refine (h.series hb hδ hf hC hD).real.2.trans ?_
  calc
    _ ≤ D * (128 * C^2 * V^2 * δ^2 * (Nn L * (H * β))) := by gcongr
    _ = _ := by ring

theorem Shifted.cov (h : Shifted P B U D G) (hb : B.H8 4 δ) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hf : Columns f C) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hJ : (J:ℝ) ≤ H * β) (hU : (U.card : ℝ) ≤ V)
    (hH : 0 ≤ H) (hβ : 0 ≤ β) (hR : 0 ≤ R) :
    item6 P f G ≤ (128 * D * C^2 * V^2 * H) * δ * (Nn L * β + R) := by
  have hn : 0 ≤ Nn L := by unfold Nn; positivity
  refine (h.bound hb hδ hf hC hD hJ hU).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith : δ^2 ≤ δ) (by positivity))
    (le_add_of_nonneg_right hR) (by positivity) (by positivity)

theorem nearby_bound [NeZero J] (h : Shifted P B (E.nearby J) D G)
    (hb : B.H8 4 δ) (hδ : 0 ≤ δ) (hf : Columns f C) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hJ : (J:ℝ) ≤ H * β) :
    item6 P f G ≤ (1152 * D * C^2 * H) * δ^2 * (Nn L * β) :=
  (h.bound hb hδ hf hC hD hJ (E.nearby_card J)).trans (le_of_eq (by ring))

end FH.J86D

#print axioms FH.J86D.pad_nn
#print axioms FH.J86D.pad_le
#print axioms FH.J86D.Rows.pad
#print axioms FH.J86D.pad_table
#print axioms FH.J86D.shifted_nn
#print axioms FH.J86D.shifted_finite
#print axioms FH.J86D.Sampled.same
#print axioms FH.J86D.Shifted.countable
#print axioms FH.J86D.valid_shifts
#print axioms FH.J86D.Shifted.series
#print axioms FH.J86D.Shifted.bound
#print axioms FH.J86D.Shifted.cov
#print axioms FH.J86D.nearby_bound
