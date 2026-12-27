import FH.D84G_Cell

/-! Family forms of H.10. On a restricted slope window use on_scope, or
apply cell directly. The literal H_10 export requires all of its Dom. -/
open FH.HI
noncomputable section
namespace FH.HR.D84G

variable {Q : Fam} {δ₀ : ℝ → ℝ} {η : Pt → ℝ}
  {νt M C Cs B cs μs c Cβ : ℝ} {D : Local}

/-- Only the point and the stated cells need probe data. -/
def TestsAt (Q : Fam) (δ₀ : ℝ → ℝ) (η : Pt → ℝ) (M : ℝ) (p : Pt) : Prop :=
  δ₀ p.R₀ ≤ 1 → (Q p).Wf ∧
    ∀ k < (Q p).J, D84P.Probes (Q p) k M (η p) (δ₀ p.R₀)

/-- Slope, admissibility, and any restrictions on the application remain
in U. All conclusions stay on that very same set of points. -/
theorem on_scope {U : Pt → Prop} (hM : 0 ≤ M) (hC : 13*M ≤ C)
    (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt) (hB : common C Cs cs νt ≤ B)
    (hη : ∀ p, U p → 0 ≤ η p ∧ η p ≤ (Nn p.L ^ 40)⁻¹)
    (hmod : ∀ p, U p → ∀ k < (Q p).J, Modulus (Q p) k Cs cs νt (δ₀ p.R₀) p.R₀)
    (hp : ∀ p, U p → TestsAt Q δ₀ η M p) :
    ∀ p, U p → δ₀ p.R₀ ≤ 1 → ∀ k < (Q p).J,
      Cell (Q p) k C B cs νt (δ₀ p.R₀) p.R₀ (η p) := by
  intro p hu hd k hk
  obtain ⟨hw, ht⟩ := hp p hu hd
  exact cell hw hM hC hCs hcs hν (hη p hu).1 (hη p hu).2 hd
    (hmod p hu k hk) (ht k hk) hB

/-- The thresholds in the three inputs can differ. -/
def OnDomain (D : Local) (μs c Cβ : ℝ) (U : Pt → Prop) : Prop :=
  ∃ (Rm : ℝ) (e1 : ℝ → ℝ) (L1 : ℝ → ℕ), (∀ R, 0 < e1 R) ∧
    ∀ p, Dom D μs c Cβ Rm e1 L1 p → U p

theorem OnDomain.both {U V : Pt → Prop} (hu : OnDomain D μs c Cβ U)
    (hv : OnDomain D μs c Cβ V) : OnDomain D μs c Cβ (fun p => U p ∧ V p) := by
  obtain ⟨r, e, l, he, h⟩ := hu
  obtain ⟨r', e', l', he', h'⟩ := hv
  refine ⟨max r r', fun R => min (e R) (e' R), fun R => max (l R) (l' R),
    fun R => lt_min (he R) (he' R), ?_⟩
  rintro p ⟨hr, hε, h₁, hev, h₄, hl, ht⟩
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  obtain ⟨he₁, he₂⟩ := le_min_iff.mp h₁
  obtain ⟨hl₁, hl₂⟩ := max_le_iff.mp hl
  exact ⟨h p ⟨hr₁, hε, he₁, hev, h₄, hl₁, ht⟩, h' p ⟨hr₂, hε, he₂, hev, h₄, hl₂, ht⟩⟩

/-- The exact family-level HR_Path statement. Only the numerical residual
estimate of H.7 is used. The H.9 assumption is needed on actual cells. -/
theorem family (hM : 0 ≤ M) (hC₀ : 0 < C) (hC : 13*M ≤ C)
    (hCs : 0 < Cs) (hcs : 0 < cs) (hν : 0 < νt) (hB : common C Cs cs νt ≤ B)
    (hη : OnDomain D μs c Cβ (fun p => 0 ≤ η p ∧ η p ≤ (Nn p.L ^ 40)⁻¹))
    (hmod : OnDomain D μs c Cβ (fun p => ∀ k < (Q p).J,
      Modulus (Q p) k Cs cs νt (δ₀ p.R₀) p.R₀))
    (hp : OnDomain D μs c Cβ (TestsAt Q δ₀ η M)) :
    H_10 D Q δ₀ η νt μs c Cβ C B cs := by
  obtain ⟨r, e, l, he, h⟩ := (hη.both hmod).both hp
  have hb : 0 < B := hCs.trans_le ((le_max_left _ _).trans hB)
  refine ⟨hC₀, hb, r, e, l, he, ?_⟩
  exact on_scope (U := Dom D μs c Cβ r e l) hM hC hCs hcs hν hB
    (fun p hu => (h p hu).1.1) (fun p hu => (h p hu).1.2) (fun p hu => (h p hu).2)

/-- Plug the existing H_7 and H_9 statements into the family proof. The
physical probe data are still separate from those two statements. -/
theorem family_at {Zper : Pt → ℝ} (S : ℝ) (hM : 0 ≤ M) (hν : 0 < νt)
    (h7 : H_7 D Zper η μs c Cβ)
    (h9 : H_9 D Q δ₀ νt μs c Cβ Cs cs)
    (hp : OnDomain D μs c Cβ (TestsAt Q δ₀ η M)) :
    let C := microscopic M S
    let B := common C Cs cs νt
    100 ≤ C ∧ S ≤ C ∧ Cs ≤ B ∧ H_10 D Q δ₀ η νt μs c Cβ C B cs := by
  obtain ⟨_, r, e, l, he, h⟩ := h7
  obtain ⟨hCs, hcs, r', e', l', he', h'⟩ := h9
  have hm : 100 ≤ microscopic M S := le_max_left _ _
  refine ⟨hm, (le_max_left _ _).trans (le_max_right _ _), le_max_left _ _,
    family hM (lt_of_lt_of_le (by norm_num) hm)
      ((le_max_right _ _).trans (le_max_right _ _)) hCs hcs hν le_rfl ?_ ?_ hp⟩
  · exact ⟨r, e, l, he, fun p hu => ⟨(h p hu).1, (h p hu).2.1⟩⟩
  · exact ⟨r', e', l', he', fun p hu k _ i => h' p hu i k⟩

#print axioms on_scope
#print axioms OnDomain.both
#print axioms family
#print axioms family_at

end FH.HR.D84G
