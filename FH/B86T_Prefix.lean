import FH.B86T_Cell
open MeasureTheory Real Filter
noncomputable section
namespace FH.B86T
open FH FH.C FH.PB FH.BR FH.B Classical FH.R5 FH.R6 FH.R6.CN

variable {M : PM} {g : ℝ} {c : Cst} {R v D : ℝ} {i k : ℕ}
  {F : ℕ → Fam M g} {l : ℕ → ℝ} {z : M.Cell}

abbrev Labels (F : ℕ → Fam M g) := Σ j, E (F j) j
def weight (c : Cst) (R : ℝ) (k : ℕ) (f : Labels F → ℝ) (a : Labels F) :=
  (1 + M.diam (supp c R a.2))^k * f a

def fiber {α : ℕ → Type*} (T : Finset (Sigma α)) (j : ℕ) :=
  T.preimage (Sigma.mk j) sigma_mk_injective.injOn

theorem splitSum {α : ℕ → Type*} (T : Finset (Sigma α)) (f : Sigma α → ℝ) :
    ∑ a ∈ T, f a = ∑ j ∈ T.image Sigma.fst, ∑ a ∈ fiber T j, f ⟨j,a⟩ := by
  unfold fiber
  rw [← Finset.sum_sigma, Finset.sigma_preimage_mk,
    Finset.filter_true_of_mem (fun a ha => Finset.mem_image_of_mem _ ha)]

theorem H8 (hr : 1 < c.ϱ) (hv : 0 < v) (hc : 1 ≤ c.Cv)
    (h : Large (jetC c.Cv k) (D+9+k) v R)
    (T : Finset (Labels F)) (f : Labels F → ℝ)
    (hb : ∀ j ∈ T.image Sigma.fst, Book c R j (F j) (l j) v)
    (hz : ∀ a ∈ T, i ≤ a.1 ∧ z ∈ supp c R a.2)
    (hf : ∀ a ∈ T, f a ≤ (c.Rj R a.1)^D * ((F a.1).lab a.2.val).book c.c₀) :
    ∑ a ∈ T, weight c R k f a ≤ HR.dlt (jetC c.Cv k) D v c.ϱ R i k := by
  have hp : 0 ≤ jetC c.Cv k := by
    have : 0 < c.Cv := by linarith
    unfold jetC; positivity
  rw [splitSum]
  refine le_trans ?_ ((series hp hv hr h i).1.sum_le_tsum (T.image Sigma.fst)
    (fun j _ => term_nn hp h.1 hr i j))
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
  simp only [if_pos (hz a ha).1]
  exact jet (hb a.1 hj) (z := z) (T := fiber T a.1)
    (fun b h' => (hz ⟨a.1,b⟩ (Finset.mem_preimage.mp h')).2) k
    (fun b => f ⟨a.1,b⟩) (fun b h' => hf ⟨a.1,b⟩ (Finset.mem_preimage.mp h'))

/-- The index type may restrict the prefix, cell and lower stage cutoff. -/
theorem sumBound {α : Type*} (f : α → ℝ) (b : ℝ) (hf : ∀ a, 0 ≤ f a)
    (h : ∀ T : Finset α, ∑ a ∈ T, f a ≤ b) : Summable f ∧ ∑' a, f a ≤ b := by
  have hs := summable_of_sum_le (f := f) hf h
  exact ⟨hs, hs.tsum_le_of_sum_le h⟩

theorem H12 (hr : 1 < c.ϱ) (hv : 0 < v) (hc : 1 ≤ c.Cv)
    (h : Large (jetC c.Cv k) (D+9+k) v R)
    (ha : Large (budget c.ϱ * (729*c.Cv)) 3 3 R)
    (T : Finset (Labels F)) (f : Labels F → ℝ)
    (hb : ∀ j ∈ T.image Sigma.fst, Book c R j (F j) (l j) v)
    (hz : ∀ a ∈ T, z ∈ supp c R a.2)
    {δ B : ℝ} (hd : 0 ≤ δ) (hB : 0 ≤ B) (hn : ∀ a ∈ T, 0 ≤ f a)
    (hf : ∀ a ∈ T, f a ≤ (c.Rj R a.1)^D * ((F a.1).lab a.2.val).book c.c₀)
    (hg : ∀ a ∈ T, f a ≤ ((F a.1).lab a.2.val).book c.c₀ *
      exp (B * (c.Rj R a.1)^(3:ℝ)) * δ) :
    ∑ a ∈ T, f a ≤ HR.varpi (clockC c.ϱ B) (1/2) v
      (HR.dlt (jetC c.Cv k) D v c.ϱ R 0 k) R δ := by
  have hp : 0 ≤ jetC c.Cv k := by
    have : 0 < c.Cv := by linarith
    unfold jetC; positivity
  rw [splitSum]
  refine clock hr hv hp hB ha h hd _ _ ?_ ?_
  · intro j hj
    exact h15 (hb j hj) (z := z) (T := fiber T j)
      (fun b h' => hz ⟨j,b⟩ (Finset.mem_preimage.mp h')) hd
      (fun b => f ⟨j,b⟩) (fun b h' => hg ⟨j,b⟩ (Finset.mem_preimage.mp h'))
  · intro j hj
    rw [term, if_pos (Nat.zero_le _)]
    refine le_trans ?_ (jet (hb j hj) (z := z) (T := fiber T j)
      (fun b h' => hz ⟨j,b⟩ (Finset.mem_preimage.mp h')) k
      (fun b => f ⟨j,b⟩) (fun b h' => hf ⟨j,b⟩ (Finset.mem_preimage.mp h')))
    apply Finset.sum_le_sum
    intro a hmem
    have hd0 := diam_nonneg (supp c R a)
    have hh := hn ⟨j,a⟩ (Finset.mem_preimage.mp hmem)
    exact le_mul_of_one_le_left hh (one_le_pow₀ (by linarith))

#print axioms splitSum
#print axioms H8
#print axioms sumBound
#print axioms H12
end FH.B86T
