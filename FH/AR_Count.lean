/-
FH.AR_Count: "there are at most 36^{m-1} connected sets of m cells containing a given cell" (the working text.md l. 418), proved for every
graph in which each vertex has at most 6 neighbours, and for the cell graph of l. 341. So `A_10_3` has no hypothesis left
except (A25). 
-/
import FH.A_Hist
import FH.A_Rot

noncomputable section
set_option linter.unusedSectionVars false
namespace FH.AR
open FH.A FH.A.Hist

section walks
variable {C : Type} [DecidableEq C] (nb : C → Fin 6 → C)
/-- end of the walk with given steps -/
def wend : C → List (Fin 6) → C
  | z, [] => z
  | z, s :: l => wend (nb z s) l
/-- visited vertices -/
def vis : C → List (Fin 6) → Finset C
  | z, [] => {z}
  | z, s :: l => insert z (vis (nb z s) l)

theorem start_mem (z : C) (l : List (Fin 6)) : z ∈ vis nb z l := by cases l <;> simp [vis]
theorem vis_append (z : C) (l₁ l₂ : List (Fin 6)) : vis nb z (l₁ ++ l₂) = vis nb z l₁ ∪ vis nb (wend nb z l₁) l₂ := by
  induction l₁ generalizing z with
  | nil => simp only [List.nil_append, vis, wend]
           rw [Finset.singleton_union, Finset.insert_eq_of_mem (start_mem nb z l₂)]
  | cons s l ih => simp only [List.cons_append, vis, wend, ih, Finset.insert_union]
theorem split_at {z y : C} {l : List (Fin 6)} (h : y ∈ vis nb z l) : ∃ l₁ l₂, l = l₁ ++ l₂ ∧ wend nb z l₁ = y := by
  induction l generalizing z with
  | nil => simp only [vis, Finset.mem_singleton] at h; exact ⟨[], [], rfl, h.symm⟩
  | cons s l ih =>
    simp only [vis, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact ⟨[], s :: l, rfl, rfl⟩
    · obtain ⟨l₁, l₂, rfl, h2⟩ := ih h; exact ⟨s :: l₁, l₂, rfl, h2⟩
/-- a detour `y → v → y` -/
theorem detour {z y v : C} {l : List (Fin 6)} (h : y ∈ vis nb z l) {s s' : Fin 6} (h1 : nb y s = v) (h2 : nb v s' = y) :
    ∃ l', l'.length = l.length + 2 ∧ vis nb z l' = insert v (vis nb z l) := by
  obtain ⟨l₁, l₂, rfl, hy⟩ := split_at nb h
  refine ⟨l₁ ++ s :: s' :: l₂, by simp; omega, ?_⟩
  rw [vis_append, vis_append, hy]
  simp only [vis, h1, h2]
  have := start_mem nb y l₂
  ext x; simp only [Finset.mem_union, Finset.mem_insert]
  constructor
  · rintro (h | rfl | h | h) <;> tauto
  · rintro (h | h | h) <;> tauto

theorem leave {adj : C → C → Prop} {Z Y : Finset C} {x y : C} (h : Relation.ReflTransGen (fun a b => a ∈ Z ∧ b ∈ Z ∧ adj a b) x y)
    (hx : x ∈ Y) (hy : y ∉ Y) : ∃ a ∈ Y, ∃ b, b ∉ Y ∧ b ∈ Z ∧ adj a b := by
  induction h with
  | refl => exact absurd hx hy
  | @tail b c _ h2 ih =>
    by_cases hb : b ∈ Y
    · exact ⟨b, hb, c, hy, h2.2.1, h2.2.2⟩
    · exact ih hb

/-- a connected set of `m` cells is the set visited by a walk of `2(m-1)` steps from any of its cells -/
theorem exists_walk {adj : C → C → Prop} (hsym : ∀ a b, adj a b → adj b a) (hnb : ∀ a b, adj a b → ∃ s, nb a s = b)
    {Z : Finset C} (hZ : CConn adj Z) {z : C} (hz : z ∈ Z) : ∃ l : List (Fin 6), l.length = 2 * (Z.card - 1) ∧ vis nb z l = Z := by
  have key : ∀ k, k + 1 ≤ Z.card → ∃ l : List (Fin 6), l.length = 2 * k ∧ vis nb z l ⊆ Z ∧ (vis nb z l).card = k + 1 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], rfl, by simpa [vis] using hz, by simp [vis]⟩
    | succ k ih =>
      intro hk
      obtain ⟨l, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨v, hv, hv'⟩ : ∃ v ∈ Z, v ∉ vis nb z l := by
        by_contra h; push_neg at h
        have := Finset.card_le_card (show Z ⊆ vis nb z l from h); omega
      obtain ⟨a, ha, b, hb, hbZ, hab⟩ := leave (hZ.2 z hz v hv) (start_mem nb z l) hv'
      obtain ⟨s, hs⟩ := hnb _ _ hab
      obtain ⟨s', hs'⟩ := hnb _ _ (hsym _ _ hab)
      obtain ⟨l', h4, h5⟩ := detour nb ha hs hs'
      refine ⟨l', by omega, ?_, ?_⟩
      · rw [h5]; exact Finset.insert_subset hbZ h2
      · rw [h5, Finset.card_insert_of_notMem hb, h3]
  have hp : 0 < Z.card := Finset.card_pos.2 hZ.1
  obtain ⟨l, h1, h2, h3⟩ := key (Z.card - 1) (by omega)
  exact ⟨l, h1, Finset.eq_of_subset_of_card_le h2 (by omega)⟩

/-- **The count of l. 418.** -/
theorem countConn {adj : C → C → Prop} (hsym : ∀ a b, adj a b → adj b a) (hnb : ∀ a b, adj a b → ∃ s, nb a s = b) : CountConn adj := by
  intro z m hm 𝒵 h
  have : 𝒵 ⊆ (Finset.univ : Finset (Fin (2*(m-1)) → Fin 6)).image fun f => vis nb z (List.ofFn f) := by
    intro Z hZ
    obtain ⟨h1, h2, h3⟩ := h Z hZ
    obtain ⟨l, h4, h5⟩ := exists_walk nb hsym hnb h1 h2
    rw [h3] at h4
    refine Finset.mem_image.2 ⟨fun i => l.get (i.cast h4.symm), Finset.mem_univ _, ?_⟩
    rw [← h5]; congr 1
    refine List.ext_get (by simp [h4]) fun n h6 h7 => by simp
  refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]; norm_num
end walks

/-! ## The cell graph -/
section cells
variable (L M : ℕ) [NeZero L] [NeZero M]
/-- a cell `(x,j)`: a site and a slab, `j ∈ ℤ_M` -/
abbrev Cell := Tor L × ZMod M
/-- "Cells are neighbours if they have the same `j` and neighbouring `x`, or the same `x` and consecutive `j`" (l. 341) -/
def CAdj (a b : Cell L M) : Prop := (a.2 = b.2 ∧ Adj L a.1 b.1) ∨ (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1))

def cnb (a : Cell L M) (s : Fin 6) : Cell L M :=
  match s with
  | 0 => (step L true a.1, a.2)
  | 1 => (step L false a.1, a.2)
  | 2 => ((a.1.1 - 1, a.1.2), a.2)
  | 3 => ((a.1.1, a.1.2 - 1), a.2)
  | 4 => (a.1, a.2 + 1)
  | 5 => (a.1, a.2 - 1)

theorem CAdj_symm (a b : Cell L M) (h : CAdj L M a b) : CAdj L M b a := by
  rcases h with ⟨h1, s, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, s, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

/-- each cell has at most 6 neighbours -/
theorem CAdj_nb (a b : Cell L M) (h : CAdj L M a b) : ∃ s, cnb L M a s = b := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := a; obtain ⟨⟨b1, b2⟩, b3⟩ := b
  rcases h with ⟨h1, s, h2⟩ | ⟨h1, h2⟩
  · simp only at h1; subst h1
    cases s <;> rcases h2 with h2 | h2 <;> simp only [step, Bool.false_eq_true, if_true, if_false, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact ⟨1, by simp [cnb, step]⟩
    · exact ⟨3, by simp [cnb]⟩
    · exact ⟨0, by simp [cnb, step]⟩
    · exact ⟨2, by simp [cnb]⟩
  · simp only [Prod.mk.injEq] at h1 h2; obtain ⟨rfl, rfl⟩ := h1
    rcases h2 with rfl | rfl
    · exact ⟨4, rfl⟩
    · exact ⟨5, by simp [cnb]⟩

theorem countCells : CountConn (CAdj L M) := countConn (cnb L M) (CAdj_symm L M) (CAdj_nb L M)

/-- **A.10(3)**, `B₀ ≤ 1` on the cell graph, from (A25) and (A28) alone. `a = b` is the case of a cell, `a, b` neighbours the
case of a midpoint. `𝒵` = any set of connected `Z` with `z ∈ S_Z`. -/
theorem A_10_3_cells (Γ : Finset (Cell L M) → ℝ) {lam0 al : ℝ} (hΓ : ∀ Z, Γ Z ≤ Real.exp (-(al * Z.card)))
    (h : lam0 + Real.log 38 ≤ al) (a b : Cell L M) (𝒵 : Finset (Finset (Cell L M)))
    (h𝒵 : ∀ Z ∈ 𝒵, CConn (CAdj L M) Z ∧ (a ∈ Z ∨ b ∈ Z)) : ∑ Z ∈ 𝒵, Γ Z * Real.exp (lam0 * Z.card) ≤ 1 :=
  A_10_3 (CAdj L M) (countCells L M) Γ hΓ h a b 𝒵 h𝒵
end cells

#print axioms countConn
#print axioms A_10_3_cells
end FH.AR
