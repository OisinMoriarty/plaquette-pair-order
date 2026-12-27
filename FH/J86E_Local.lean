/-
Admissible samples of the second-density kernel, and local packet bounds
for the two correction types. All normalization factors are explicit.
-/
import FH.J86E_Packet
import FH.J86E_Counts
import FH.J86E_Incidence

open FH.HI MeasureTheory
noncomputable section
namespace FH.J86.E

variable {L J : ℕ} [NeZero L] {α γ : Type*} {B : Book L J α} {R : Book L J γ}
  {A C δ D : ℝ} {f : Link L → HI.Site L → ℝ} {U : Shifts J}

/-- Fixed-point inputs independent of the representation or history. -/
structure Data (B : Book L J α) (f : Link L → HI.Site L → ℝ) (A C δ : ℝ) : Prop where
  mass : 0 ≤ A
  col : 0 ≤ C
  small : 0 ≤ δ
  columns : Columns f C
  h8 : B.H8 5 δ

theorem Data.slice (h : Data B f A C δ) :
    Slice (fullTable B f A) (c20 A C * δ * Nn L) :=
  full_slice h.h8 h.mass h.col h.columns

theorem data_of_H11 {ℓ : ℝ × ℝ → ℝ} (h : H_11 ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L], Even L → ∀ (p : HI.Site L) (u : ℝ), PU p u →
      ∀ (f : Link L → HI.Site L → ℝ), Q84M.PartOf ℓ p u f →
      ∀ (J : ℕ) (B : Book L J α) (A δ : ℝ), 0 ≤ A → 0 ≤ δ → B.H8 5 δ → Data B f A C δ := by
  obtain ⟨C, hC, hc⟩ := columns_of_H11 h
  exact ⟨C, hC, fun L _ ev p u hu f hf J B A δ hA hd h8 =>
    ⟨hA, hC, hd, hc L ev p u hu f hf, h8⟩⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {k l : Fin J} {i j : Link L} {z : V} {m : ℝ}

/-- A complete density sample has one pair of time cells, with both
zero sums for every potential contributing to this sample. Different
atoms, histories and links may use different samples. -/
def Sample (B : Book L J α) (f : Link L → HI.Site L → ℝ) (A : ℝ) (U : Shifts J)
    (k l : Fin J) (i j : Link L) (z : V) : Prop :=
  ∃ (s t : Fin J) (K : α → Density L V), Included U k s ∧ Included U l t ∧
    (∀ a, VV B A a s t (K a)) ∧ z = ∑' a, pair f i j (K a)

omit [NormedSpace ℝ V] in
theorem VV.zero (B : Book L J α) (hA : 0 ≤ A) (a : α) (k l : Fin J) :
    VV B A a k l (0 : Density L V) := by
  refine VV.of_legs (fun _ => by simp [ZeroLeg]) (fun _ => by simp [ZeroLeg])
    (by simp) ?_
  intro x y
  simpa using mul_nonneg hA (B.nonneg a)

theorem Sample.finite (hA : 0 ≤ A) (f : Link L → HI.Site L → ℝ) (i j : Link L)
    {s t : Fin J} (hs : Included U k s) (ht : Included U l t) (d : Finset α)
    {K : α → Density L V} (hk : ∀ a ∈ d, VV B A a s t (K a)) :
    Sample B f A U k l i j (∑ a ∈ d, pair f i j (K a)) := by
  classical
  let H : α → Density L V := fun a => if a ∈ d then K a else 0
  refine ⟨s, t, H, hs, ht, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ d
    · simpa only [H, if_pos ha] using hk a ha
    · simpa only [H, if_neg ha] using VV.zero (V := V) B hA a s t
  · rw [tsum_eq_sum (s := d) (fun a ha => by simp [H, ha, pair])]
    exact Finset.sum_congr rfl fun a ha => by simp only [H, if_pos ha]

theorem Sample.offdiag (h : Sample B f A U k l i j z) (d : Data B f A C δ) :
    ‖z‖ ≤ window U (fullTable B f A) k l i j := by
  obtain ⟨s, t, K, hs, ht, hk, rfl⟩ := h
  exact (all_pair d.h8 d.mass d.col d.columns i j s t hk).trans (d.slice.le_window hs ht i j)

theorem Sample.diag (h : Sample B f A U k k i i z) (d : Data B f A C δ) :
    ‖z‖ ≤ halo U (fullTable B f A) (i,k) := by
  obtain ⟨s, t, K, hs, _, hk, rfl⟩ := h
  exact (all_pair d.h8 d.mass d.col d.columns i i s t hk).trans (d.slice.le_halo hs t i)

theorem Packet.offdiag (h : Packet (Sample B f A U k l i j) m z) (d : Data B f A C δ) :
    ‖z‖ ≤ window U (fullTable B f A) k l i j * m :=
  h.bound (d.slice.window_nonneg U k l i j) (fun _ hv => hv.offdiag d)

theorem Packet.diag (h : Packet (Sample B f A U k k i i) m z) (d : Data B f A C δ) :
    ‖z‖ ≤ halo U (fullTable B f A) (i,k) * m :=
  h.bound (d.slice.halo_nonneg U (i,k)) (fun _ hv => hv.diag d)

/-- One correction label of the AA kernel paired with density samples.
The mass bound concerns this label at the indicated links and cells. -/
def AACorr (R : Book L J γ) (D : ℝ) (a : γ) (B : Book L J α)
    (f : Link L → HI.Site L → ℝ) (A : ℝ) (U : Shifts J)
    (k l : Fin J) (i j : Link L) (z : V) : Prop :=
  ∃ m, Packet (Sample B f A U k l i j) m z ∧ m ≤ D * R.mass a ∧
    (0 < m → touches R a k i ∧ touches R a l j)

/-- One label of the correction to the l-leg in H19(iii). -/
def LCorr (R : Book L J γ) (D : ℝ) (a : γ) (B : Book L J α)
    (f : Link L → HI.Site L → ℝ) (A : ℝ) (U : Shifts J)
    (k : Fin J) (i : Link L) (z : V) : Prop :=
  ∃ m, Packet (Sample B f A U k k i i) m z ∧ m ≤ D * R.mass a ∧
    (0 < m → touches R a k i)

theorem AACorr.bound {a : γ} (h : AACorr R D a B f A U k l i j z)
    (d : Data B f A C δ) (hD : 0 ≤ D) :
    ‖z‖ ≤ window U (fullTable B f A) k l i j * (D * twoFee R a k l i j) := by
  obtain ⟨m, hm, hu, hl⟩ := h
  exact (hm.offdiag d).trans <| mul_le_mul_of_nonneg_left (twoFee_bound hD hu hl)
    (d.slice.window_nonneg U k l i j)

theorem LCorr.bound {a : γ} (h : LCorr R D a B f A U k i z)
    (d : Data B f A C δ) (hD : 0 ≤ D) :
    ‖z‖ ≤ halo U (fullTable B f A) (i,k) * (D * oneFee R a k i) := by
  obtain ⟨m, hm, hu, hl⟩ := h
  exact (hm.diag d).trans <| mul_le_mul_of_nonneg_left (oneFee_bound hD hu hl)
    (d.slice.halo_nonneg U (i,k))

theorem Sample.series [CompleteSpace V] (d : Data B f A C δ) (i j : Link L)
    {s t : Fin J} (hs : Included U k s) (ht : Included U l t)
    {K : α → Density L V} (hk : ∀ a, VV B A a s t (K a)) :
    Summable (fun a => pair f i j (K a)) ∧
    Sample B f A U k l i j (∑' a, pair f i j (K a)) :=
  ⟨pair_summable d.h8 d.mass d.col d.columns i j s t hk,
    ⟨s, t, K, hs, ht, hk, rfl⟩⟩

/-- The bare second a-derivative at an ordinary event is u². -/
theorem bare_events {S : Type} {Q : HR.Path L} {k : Fin Q.J}
    {B : Book L Q.J α} {U : Shifts Q.J} {ω : Q.Ω} (e : Finset S)
    (he : (e.card : ℝ) = count Q i k ω) (u : S → ℝ) (v : S → V)
    (hu : ∀ t ∈ e, |u t| ≤ 2) (hv : ∀ t ∈ e, Sample B f A U k k i i (v t)) :
    Packet (Sample B f A U k k i i) (4 * count Q i k ω) (∑ t ∈ e, (u t)^2 • v t) := by
  rw [← he]
  refine Packet.events e (fun t => (u t)^2) v hv (fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hu t ht) 2).trans (by norm_num)

/-- Each event contributes unit mass in the bare l-derivative. -/
theorem third_events {S : Type} {Q : HR.Path L} {k : Fin Q.J}
    {B : Book L Q.J α} {U : Shifts Q.J} {ω : Q.Ω} (e : Finset S)
    (he : (e.card : ℝ) = count Q i k ω) (v : S → V)
    (hv : ∀ t ∈ e, Sample B f A U k k i i (v t)) :
    Packet (Sample B f A U k k i i) (count Q i k ω) (∑ t ∈ e, v t) := by
  have h := Packet.events e (fun _ => (1:ℝ)) v hv (D := 1) (fun _ _ => by simp)
  simpa only [one_smul, one_mul, he] using h

end FH.J86.E
#print axioms FH.J86.E.Sample.series
#print axioms FH.J86.E.bare_events
#print axioms FH.J86.E.third_events

#print axioms FH.J86.E.Data.slice
#print axioms FH.J86.E.data_of_H11
#print axioms FH.J86.E.VV.zero
#print axioms FH.J86.E.Sample.finite
#print axioms FH.J86.E.Sample.offdiag
#print axioms FH.J86.E.Sample.diag
#print axioms FH.J86.E.Packet.offdiag
#print axioms FH.J86.E.Packet.diag
#print axioms FH.J86.E.AACorr.bound
#print axioms FH.J86.E.LCorr.bound
