/-
H19 from H18 and fixed-label data. This assembly uses J86E's
H20 and count estimates directly. In particular no scalar upper bound
on (iii) or on the deterministic q sums is an input.
-/
import FH.J86S_Third
import FH.J86S_Items
import FH.J86S_Pointwise

open MeasureTheory FH.HI FH.HR FH.Q84M
noncomputable section
namespace FH.J86S

/-- Quantities chosen independently of δ and of the volume. -/
def supC (T R V A C H : ℝ) : ℝ := firstC T R (sampleC V A C) H

def eventC (m F T R V A C H D K : ℝ) : ℝ :=
  rateC m F T (supC T R V A C H) (J86.E.c3v V T A C D K)

variable {T R V A C H m F D K : ℝ}
theorem supC_nonneg (hT : 0 ≤ T) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hA : 0 ≤ A) (C : ℝ) (hH : 0 ≤ H) : 0 ≤ supC T R V A C H :=
  firstC_nonneg hT hR (sampleC_nonneg hV hA C) hH

theorem eventC_nonneg (hm : 0 ≤ m) (hF : 0 ≤ F)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hA : 0 ≤ A) (C : ℝ) (hH : 0 ≤ H) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    0 ≤ eventC m F T R V A C H D K :=
  rateC_nonneg hm hF hT (supC_nonneg hT hR hV hA C hH)
    (J86.E.c3v_nonneg hV hT hA C hD hK)

variable {α γ σ ι : Type*} {p : Pt} {D₀ : Local} {Q : HR.Path p.L}
    {f : Link p.L → HI.Site p.L → ℝ} {d : Link p.L → ℝ}
    {B : J86.Book p.L Q.J α} {LBook : J86.Book p.L Q.J γ}
    {B' : J86.Book p.L Q.J σ} {ev : Events Q ι} {Y : Third Q γ} {Yscope : Scope γ}
    {W W' : J86.E.Shifts Q.J} {rates : Rates Q σ}
    {δ exact3 Cmic U η : ℝ}

/-- Direct fixed-point interface. The two sample windows may differ.
For the deterministic identity use the same cell if available, and
for the l,v,v experiment use a uniformly bounded family of shifts.
The law must justify the displayed scalar identities for these terms. -/
theorem DensityMoment.both
    (s : DensityMoment Q f d (exactMoment D₀ p f d) R)
    (data : J86.E.Data B f A C δ) (counts : J86.E.Counts Q K)
    (hs : s.Admitted B A W) (hw : (W.card : ℝ) ≤ V)
    (h18 : ∀ k : Fin Q.J, H18Cell Q f d k H)
    (h0 : 0 ≤ ∑ i, exactMoment D₀ p f d i)
    (h3 : Y.Valid Yscope B LBook f A D W') (hL : LBook.H8 0 δ)
    (hw' : (W'.card : ℝ) ≤ V) (hD : 0 ≤ D)
    (hr : rates.Valid B' f d m) (S : Scope σ) (h8 : B'.H8 6 δ)
    (hl : LeftVersion Q) (hm : 0 ≤ m) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    (hT : 0 ≤ T) (hJ : (Q.J : ℝ) ≤ T * p.β) (hb : 0 ≤ p.β)
    (hd1 : δ ≤ 1) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (he : ev.A f d + rates.one B' S + rates.two B' S f + Y.mean Yscope +
      rates.four B' S f - exact3 ≤ η)
    (hc : exact3 ≤ Cmic * MM D₀ p f d) (hu : 0 ≤ U) (hη : η ≤ U * (Nn p.L * p.β)) :
    ∃ g, Control Q f d g ∧ budget Q g ≤ supC T R V A C H * MM D₀ p f d ∧
      ev.A f d ≤ ((Cmic + U) + eventC m F T R V A C H D K * δ) * MM D₀ p f d := by
  letI := counts.prob
  have hV := (Nat.cast_nonneg W.card).trans hw
  have hq := s.first data hw hs h18 h0
  have hm3 := (h3.bound data counts hD hL hw' hd1 hJ).2
  exact hq.both hr S h8 hl hm hF hf hT hJ hb data.small hd1 hH
    (sampleC_nonneg hV data.mass C) hR
    (J86.E.c3v_nonneg hV hT data.mass C hD counts.pos)
    hm3 he hc hu hη

/-- The undifferenced and difference bounds can be
chosen before the point, even though the probed law varies. -/
theorem uniform_columns {ℓ : ℝ × ℝ → ℝ} (h : HI.H_11 ℓ) :
    ∃ F C : ℝ, 0 ≤ F ∧ 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L], Even L →
      ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ f : Link L → HI.Site L → ℝ,
      PartOf ℓ p u f → (∀ i x, |f i x| ≤ F) ∧ J86.Columns f C := by
  obtain ⟨F,hF,hf⟩ := pointwise h
  obtain ⟨C,hC,hc⟩ := J86.columns_of_H11 h
  exact ⟨F,C,hF,hC,fun L _ ev p u hu f he =>
    ⟨hf L ev p u hu f he,hc L ev p u hu f he⟩⟩

end FH.J86S
#print axioms FH.J86S.supC_nonneg
#print axioms FH.J86S.eventC_nonneg
#print axioms FH.J86S.DensityMoment.both
#print axioms FH.J86S.uniform_columns
