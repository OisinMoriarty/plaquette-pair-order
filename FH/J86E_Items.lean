/-
Item 5 and H19(iii) from local differentiated data. No hypothesis on the
sum over correction labels is required beyond the incidence bound H8.
-/
import FH.J86E_Glue

open FH.HI MeasureTheory
noncomputable section
namespace FH.J86.E

variable {L J : ℕ} [NeZero L] {α γ Ω V : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Measure Ω}
  {B : Book L J α} {R : Book L J γ} {f : Link L → HI.Site L → ℝ}
  {C A δ D : ℝ} {U : Shifts J} {k l : Fin J} {i j : Link L} {a : γ}

theorem aa_one (d : Data B f A C δ) (hD : 0 ≤ D)
    {Y : Ω → V} (hm : AEStronglyMeasurable Y P)
    (hy : ∀ᵐ ω ∂P, AACorr R D a B f A U k l i j (Y ω)) :
    Bounded P Y (window U (fullTable B f A) k l i j * (D * twoFee R a k l i j)) :=
  ⟨hm, hy.mono fun _ hω => hω.bound d hD⟩

theorem l_one (d : Data B f A C δ) (hD : 0 ≤ D)
    {Z : Ω → V} (hm : AEStronglyMeasurable Z P)
    (hz : ∀ᵐ ω ∂P, LCorr R D a B f A U k i (Z ω)) :
    Bounded P Z (halo U (fullTable B f A) (i,k) * (D * oneFee R a k i)) :=
  ⟨hm, hz.mono fun _ hω => hω.bound d hD⟩

theorem aa_finite (d : Data B f A C δ) (hD : 0 ≤ D) (s : Finset γ)
    {Y : γ → Ω → V} (hm : ∀ a ∈ s, AEStronglyMeasurable (Y a) P)
    (hy : ∀ a ∈ s, ∀ᵐ ω ∂P, AACorr R D a B f A U k l i j (Y a ω)) :
    Bounded P (fun ω => ∑ a ∈ s, Y a ω)
      (window U (fullTable B f A) k l i j * aaFin R D s k l i j) := by
  have he := Bounded.sum s (fun a ha => aa_one d hD (hm a ha) (hy a ha))
  simpa only [aaFin, Finset.mul_sum] using he

theorem l_finite (d : Data B f A C δ) (hD : 0 ≤ D) (hr : R.H8 0 δ) (s : Finset γ)
    {Z : γ → Ω → V} (hm : ∀ a ∈ s, AEStronglyMeasurable (Z a) P)
    (hz : ∀ a ∈ s, ∀ᵐ ω ∂P, LCorr R D a B f A U k i (Z a ω)) :
    Bounded P (fun ω => ∑ a ∈ s, Z a ω)
      (halo U (fullTable B f A) (i,k) * (2 * D * δ)) := by
  refine (Bounded.sum s (fun a ha => l_one d hD (hm a ha) (hz a ha))).mono ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (oneFee_fin hr k i s) hD).trans (le_of_eq (by ring)))
    (d.slice.halo_nonneg U (i,k))

section finite

variable {Q : HR.Path L} {K : ℝ} {B : Book L Q.J α} {R : Book L Q.J γ}
  {U : Shifts Q.J} {X : Single L Q.J Q.Ω V}

theorem item5_finite (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    (hr : R.H8 3 δ) (s : Finset γ)
    {Y : γ → Double L Q.J Q.Ω V}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ,
      Packet (Sample B f A U k k i i) (4 * count Q i k ω) (X k i ω))
    (hn : ∀ a ∈ s, ∀ k l i j, AEStronglyMeasurable (Y a k l i j) Q.ℙ)
    (hy : ∀ a ∈ s, ∀ k l i j, ∀ᵐ ω ∂Q.ℙ, AACorr R D a B f A U k l i j (Y a k l i j ω)) :
    Estimate Q.ℙ (item5Value X (fun k l i j ω => ∑ a ∈ s, Y a k l i j ω))
      (budget5 U.card (c20 A C * δ * Nn L) D K δ Q.J) :=
  item5_core d h hD (aaFin_test hr hD d.small s) hm hx
    (fun k l i j => aa_finite d hD s (Y := fun a => Y a k l i j)
      (fun a ha => hn a ha k l i j) (fun a ha => hy a ha k l i j))

theorem third_finite (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    (hr : R.H8 0 δ) (s : Finset γ)
    {Z : γ → Single L Q.J Q.Ω V}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ,
      Packet (Sample B f A U k k i i) (count Q i k ω) (X k i ω))
    (hn : ∀ a ∈ s, ∀ k i, AEStronglyMeasurable (Z a k i) Q.ℙ)
    (hz : ∀ a ∈ s, ∀ k i, ∀ᵐ ω ∂Q.ℙ, LCorr R D a B f A U k i (Z a k i ω)) :
    Estimate Q.ℙ (thirdValue X (fun k i ω => ∑ a ∈ s, Z a k i ω))
      (budget3 U.card (c20 A C * δ * Nn L) D K δ Q.J) :=
  third_core d h hD hm hx (fun k i =>
    l_finite d hD hr s (Z := fun a => Z a k i)
      (fun a ha => hn a ha k i) (fun a ha => hz a ha k i))

end finite

variable [Countable γ] [CompleteSpace V]

theorem aa_family [IsFiniteMeasure P] (d : Data B f A C δ) (hD : 0 ≤ D)
    (hr : R.H8 3 δ) {Y : γ → Ω → V}
    (hm : ∀ a, AEStronglyMeasurable (Y a) P)
    (hy : ∀ a, ∀ᵐ ω ∂P, AACorr R D a B f A U k l i j (Y a ω)) :
    L1Family P Y (fun _ => window U (fullTable B f A) k l i j * aa R D k l i j) := by
  have he := Bounded.family (fun a => aa_one d hD (hm a) (hy a))
    (((twoFee_summable hr k l i j).mul_left D).mul_left _)
  simpa only [aa, tsum_mul_left] using he

theorem l_family [IsFiniteMeasure P] (d : Data B f A C δ) (hD : 0 ≤ D)
    (hr : R.H8 0 δ) {Z : γ → Ω → V}
    (hm : ∀ a, AEStronglyMeasurable (Z a) P)
    (hz : ∀ a, ∀ᵐ ω ∂P, LCorr R D a B f A U k i (Z a ω)) :
    L1Family P Z (fun _ => halo U (fullTable B f A) (i,k) * (D * ∑' a, oneFee R a k i)) := by
  have he := Bounded.family (fun a => l_one d hD (hm a) (hz a))
    (((oneFee_summable hr k i).mul_left D).mul_left _)
  simpa only [tsum_mul_left] using he

theorem aa_all [IsFiniteMeasure P] (d : Data B f A C δ) (hD : 0 ≤ D)
    (hr : R.H8 3 δ) {Y : γ → Ω → V}
    (hm : ∀ a, AEStronglyMeasurable (Y a) P)
    (hy : ∀ a, ∀ᵐ ω ∂P, AACorr R D a B f A U k l i j (Y a ω)) :
    Bounded P (fun ω => ∑' a, Y a ω)
      (window U (fullTable B f A) k l i j * aa R D k l i j) := by
  have he := aa_family d hD hr hm hy
  exact ⟨he.total.aestronglyMeasurable, he.bound⟩

theorem l_all [IsFiniteMeasure P] (d : Data B f A C δ) (hD : 0 ≤ D)
    (hr : R.H8 0 δ) {Z : γ → Ω → V}
    (hm : ∀ a, AEStronglyMeasurable (Z a) P)
    (hz : ∀ a, ∀ᵐ ω ∂P, LCorr R D a B f A U k i (Z a ω)) :
    Bounded P (fun ω => ∑' a, Z a ω)
      (halo U (fullTable B f A) (i,k) * (2 * D * δ)) := by
  have he := l_family d hD hr hm hz
  refine ⟨he.total.aestronglyMeasurable, he.bound.mono fun _ hω => hω.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (oneFee_sum hr k i) hD).trans (le_of_eq (by ring)))
    (d.slice.halo_nonneg U (i,k))

section infinite

variable {Q : HR.Path L} {K : ℝ} {B : Book L Q.J α} {R : Book L Q.J γ}
  {U : Shifts Q.J} {X : Single L Q.J Q.Ω V}

theorem item5_all (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    (hr : R.H8 3 δ)
    {Y : γ → Double L Q.J Q.Ω V}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ,
      Packet (Sample B f A U k k i i) (4 * count Q i k ω) (X k i ω))
    (hn : ∀ a k l i j, AEStronglyMeasurable (Y a k l i j) Q.ℙ)
    (hy : ∀ a k l i j, ∀ᵐ ω ∂Q.ℙ, AACorr R D a B f A U k l i j (Y a k l i j ω)) :
    Estimate Q.ℙ (item5Value X (fun k l i j ω => ∑' a, Y a k l i j ω))
      (budget5 U.card (c20 A C * δ * Nn L) D K δ Q.J) := by
  letI := h.prob
  exact item5_core d h hD (aa_test hr hD d.small) hm hx
    (fun k l i j => aa_all d hD hr (Y := fun a => Y a k l i j)
      (fun a => hn a k l i j) (fun a => hy a k l i j))

theorem third_all (d : Data B f A C δ) (h : Counts Q K) (hD : 0 ≤ D)
    (hr : R.H8 0 δ)
    {Z : γ → Single L Q.J Q.Ω V}
    (hm : ∀ k i, AEStronglyMeasurable (X k i) Q.ℙ)
    (hx : ∀ k i, ∀ᵐ ω ∂Q.ℙ,
      Packet (Sample B f A U k k i i) (count Q i k ω) (X k i ω))
    (hn : ∀ a k i, AEStronglyMeasurable (Z a k i) Q.ℙ)
    (hz : ∀ a k i, ∀ᵐ ω ∂Q.ℙ, LCorr R D a B f A U k i (Z a k i ω)) :
    Estimate Q.ℙ (thirdValue X (fun k i ω => ∑' a, Z a k i ω))
      (budget3 U.card (c20 A C * δ * Nn L) D K δ Q.J) := by
  letI := h.prob
  exact third_core d h hD hm hx (fun k i =>
    l_all d hD hr (Z := fun a => Z a k i)
      (fun a => hn a k i) (fun a => hz a k i))

end infinite
end FH.J86.E

#print axioms FH.J86.E.aa_one
#print axioms FH.J86.E.l_one
#print axioms FH.J86.E.aa_finite
#print axioms FH.J86.E.l_finite
#print axioms FH.J86.E.item5_finite
#print axioms FH.J86.E.third_finite
#print axioms FH.J86.E.aa_family
#print axioms FH.J86.E.l_family
#print axioms FH.J86.E.aa_all
#print axioms FH.J86.E.l_all
#print axioms FH.J86.E.item5_all
#print axioms FH.J86.E.third_all
