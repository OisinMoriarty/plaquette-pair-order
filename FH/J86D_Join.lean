/-
The eleven joining partitions on one probability space. The local
representations must be supplied by the differentiated expansion.
All constants in Costs are uniform in the point and the sampling mesh.
-/
import FH.J86D_Windows
import FH.J86E_Variable
import FH.J86M_Items
import FH.J86S_Both

open MeasureTheory FH.HI FH.HR FH.Q84M FH.J86
noncomputable section
namespace FH.J86D.Join

/-- Normalizations fixed before the cutoff. The column constants C and F
will be selected separately, using H.11. -/
structure Costs where
  clock : ℝ
  shifts : ℝ
  density : ℝ
  current : ℝ
  count : ℝ
  product : ℝ
  primitive : ℝ
  linked : ℝ
  osc : ℝ
  sample : ℝ
  clock_nn : 0 ≤ clock
  shifts_nn : 0 ≤ shifts
  density_nn : 0 ≤ density
  current_nn : 0 ≤ current
  count_nn : 0 ≤ count
  product_nn : 0 ≤ product
  primitive_nn : 0 ≤ primitive
  linked_nn : 0 ≤ linked
  osc_nn : 0 ≤ osc
  sample_nn : 0 ≤ sample

def Costs.five (c : Costs) (C : ℝ) : ℝ :=
  E.c5v c.shifts c.clock c.density C c.current c.count

def Costs.six (c : Costs) (C : ℝ) : ℝ :=
  128 * c.product * C^2 * c.shifts^2 * c.clock

def Costs.join (c : Costs) (C F : ℝ) : ℝ :=
  max (max (J86S.linkedC c.linked F c.clock) (J86M.coeff c.primitive c.osc c.clock F))
      (max (c.five C) (c.six C))

variable {L : ℕ} [NeZero L] {α ι : Type*} {Q : HR.Path L}
    {B : Book L Q.J α} {U : E.Shifts Q.J}
    {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
    {ev : J86S.Events Q ι} {g : J86S.Index Q → Q.Ω → ℝ}
    {C F δ β b : ℝ} {c : Costs} {T : Fin 11 → ℝ}

/-- Common deterministic and path inputs. In particular both H18
estimates are required for each cell. -/
structure Core (Q : HR.Path L) (B : Book L Q.J α) (U : E.Shifts Q.J)
    (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (c : Costs) (δ β : ℝ) : Prop where
  h8 : B.H8 10 δ
  counts : E.Counts Q c.count
  left : J86S.LeftVersion Q
  h18 : ∀ k : Fin Q.J, H18Cell Q f d k c.osc
  size : (Q.J : ℝ) ≤ c.clock * β
  card : (U.card : ℝ) ≤ c.shifts
  beta : 0 ≤ β
  small : 0 ≤ δ
  unit : δ ≤ 1

structure Kernel (f : Link L → HI.Site L → ℝ) (C F : ℝ) : Prop where
  col : 0 ≤ C
  sup : 0 ≤ F
  hcol : Columns f C
  point : ∀ i x, |f i x| ≤ F

theorem of_H11 {ℓ : ℝ × ℝ → ℝ} (h : HI.H_11 ℓ) :
    ∃ C F : ℝ, 0 ≤ C ∧ 0 ≤ F ∧
      ∀ (L : ℕ) [NeZero L], Even L → ∀ (r : HI.Site L) (u : ℝ), PU r u →
        ∀ f : Link L → HI.Site L → ℝ, PartOf ℓ r u f → Kernel f C F := by
  obtain ⟨F,C,hF,hC,hk⟩ := J86S.uniform_columns h
  refine ⟨C,F,hC,hF,?_⟩
  intro L nz he r u hp f hf
  exact ⟨hC,hF,(hk L he r u hp f hf).2,(hk L he r u hp f hf).1⟩

theorem Core.data (h : Core Q B U f d c δ β) (k : Kernel f C F) :
    E.Data B f c.density C δ :=
  ⟨c.density_nn,k.col,h.small,k.hcol,h.h8.mono (by norm_num)⟩

/-- Bare diagonal and labelled corrections for item 5. The two clocks
are still present. No summation or Schur bound is required of the expansion. -/
def Fifth (Q : HR.Path L) (B : Book L Q.J α) (U : E.Shifts Q.J)
    (f : Link L → HI.Site L → ℝ) (c : Costs) (T : Fin 11 → ℝ) : Prop :=
  ∃ (X : E.Single L Q.J Q.Ω ℂ) (Y : α → E.Double L Q.J Q.Ω ℂ),
    (∀ k i, AEStronglyMeasurable (X k i) Q.ℙ) ∧
    (∀ k i, ∀ᵐ ω ∂Q.ℙ, E.Packet (E.Sample B f c.density U k k i i)
      (4 * E.count Q i k ω) (X k i ω)) ∧
    (∀ a k l i j, AEStronglyMeasurable (Y a k l i j) Q.ℙ) ∧
    (∀ a k l i j, ∀ᵐ ω ∂Q.ℙ,
      E.AACorr B c.current a B f c.density U k l i j (Y a k l i j ω)) ∧
    T 4 = ∫ ω, (E.item5Value X (fun k l i j ω => ∑' a, Y a k l i j ω) ω).re ∂Q.ℙ

def Sixth (Q : HR.Path L) (B : Book L Q.J α) (U : E.Shifts Q.J)
    (f : Link L → HI.Site L → ℝ) (c : Costs) (T : Fin 11 → ℝ) : Prop :=
  ∃ G : α × α → Q.Ω → Mixed L Q.J, Shifted Q.ℙ B U c.product G ∧
    T 5 = item6 Q.ℙ f G

variable [Countable α]

/-- Identities in zero-based CovItems order. Both mirrors are separate.
The countable label type includes the case of a finite family. -/
structure Parts (Q : HR.Path L) (B : Book L Q.J α) (U : E.Shifts Q.J)
    (ev : J86S.Events Q ι) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
    (c : Costs) (T : Fin 11 → ℝ) : Prop where
  bare : ev.Bounded
  square : ∀ z, Integrable (ev.square f d z) Q.ℙ
  measurable : ∀ z, AEStronglyMeasurable (ev.bare f d z) Q.ℙ
  connected : ∃ R : J86S.Connected Q α, R.Valid B f d c.linked ∧
    T 0 = R.one B (.series inferInstance) ev f d ∧
    T 6 = R.seven B (.series inferInstance) f ∧
    T 7 = R.eight B (.series inferInstance) f ∧
    T 10 = R.eleven B (.series inferInstance) f
  currents : J86M.Identified Q f d B c.primitive T
  fifth : Fifth Q B U f c T
  sixth : Sixth Q B U f c T

theorem Fifth.bound (h : Fifth Q B U f c T) (a : Core Q B U f d c δ β)
    (k : Kernel f C F) (hb : 0 ≤ b) :
    T 4 ≤ c.five C * δ * (Nn L * β + b) := by
  obtain ⟨X,Y,hm,hx,hn,hy,ht⟩ := h
  exact E.item5_cov_v (a.data k) a.counts c.current_nn (a.h8.mono (by norm_num))
    (X := X) (Y := Y) hm hx hn hy a.card a.unit c.clock_nn a.size a.beta hb ht

omit [Countable α] in
theorem Sixth.bound (h : Sixth Q B U f c T) (a : Core Q B U f d c δ β)
    (k : Kernel f C F) (hb : 0 ≤ b) :
    T 5 ≤ c.six C * δ * (Nn L * β + b) := by
  letI := a.counts.prob
  obtain ⟨G,hG,ht⟩ := h
  rw [ht]
  exact hG.cov (a.h8.mono (by norm_num)) a.small a.unit k.hcol k.col c.product_nn
    a.size a.card c.clock_nn a.beta hb

/-- No condition on A or B other than the simultaneous field control.
The same g is used by the bare, mixed-current and other corrections. -/
theorem Parts.bounds (h : Parts Q B U ev f d c T) (a : Core Q B U f d c δ β)
    (k : Kernel f C F) (hg : J86S.Control Q f d g) :
    T 0 ≤ 4 * ev.A f d + c.join C F * δ * J86S.budget Q g ∧
    ∀ j, j ≠ 0 → T j ≤ c.join C F * δ * (Nn L * β + J86S.budget Q g) := by
  letI := a.counts.prob
  have hb := J86S.budget_nonneg Q g
  have hv := add_nonneg (mul_nonneg (show 0 ≤ Nn L by unfold Nn; positivity) a.beta) hb
  have hs : J86S.linkedC c.linked F c.clock ≤ c.join C F :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hm : J86M.coeff c.primitive c.osc c.clock F ≤ c.join C F :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have he : c.five C ≤ c.join C F := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd : c.six C ≤ c.join C F := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨R,hr,t0,t6,t7,t10⟩ := h.connected
  obtain ⟨h0,h6,h7,h10⟩ := hr.items (.series inferInstance) (a.h8.mono (by norm_num))
    hg a.left c.linked_nn k.sup k.point c.clock_nn a.size a.beta a.small
    h.bare h.square h.measurable
  have hM := J86M.items_fixed c.primitive_nn c.osc_nn c.clock_nn k.sup a.beta a.size
    a.counts.prob a.small a.h8 k.point a.h18 (S := J86S.radius Q g) (fun z => hg.sup z)
    (J86S.sum_radius_sq Q g).le h.currents
  have target := hM.mono hm a.small hv
  have grow {x : ℝ} (hx : x ≤ c.join C F) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx a.small) hv
  constructor
  · rw [t0]
    exact h0.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs a.small) hb))
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · exact target 1 (by simp)
  · exact target 2 (by simp)
  · exact target 3 (by simp)
  · exact (h.fifth.bound a k hb).trans (grow he)
  · exact (h.sixth.bound a k hb).trans (grow hd)
  · exact t6.le.trans (h6.trans (grow hs))
  · exact t7.le.trans (h7.trans (grow hs))
  · exact target 8 (by simp)
  · exact target 9 (by simp)
  · exact t10.le.trans (h10.trans (grow hs))

end FH.J86D.Join

#print axioms FH.J86D.Join.of_H11
#print axioms FH.J86D.Join.Core.data
#print axioms FH.J86D.Join.Fifth.bound
#print axioms FH.J86D.Join.Sixth.bound
#print axioms FH.J86D.Join.Parts.bounds
