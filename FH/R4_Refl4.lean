/-
FH.R4_Refl4: the potential of the torus is invariant under the reflections of the axes (`PhiT_refl`). `PhiT` counts every translation class by the part of its supports in `[0,d)²×[0,J)`;
the reflected domain is `(-d,0]`, and its part `(-d,0)` is moved back by one period. No axioms, no `sorry`.
-/
import FH.R4_Refl3
import FH.P_Hold
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.R4
open FH FHG FH.R3
open Classical in
def kap (d J : ℕ) (A X : Finset Cell) : ℝ := if X.Nonempty ∧ 4 * cdiam X < min d J then ((X ∩ A).card : ℝ) / X.card else 0
def TT (Φ : MPot) (d J : ℕ) (A : Finset Cell) (L : History) : ℝ := ∑' X, kap d J A X * Φ X L []
theorem liftM_nil (d J : ℕ) : FHG.liftM d J [] = [] := by unfold FHG.liftM; simp
theorem PhiT_TT (Φ : MPot) (d J : ℕ) (w : Word) (l : List Timed) : PhiT Φ d J w l [] = TT Φ d J (tcells d J) (liftH d J w l) := by
  unfold PhiT TT kap; rw [liftM_nil]; exact tsum_congr fun X => by split_ifs <;> simp
def ce (e : Site ≃ Site) : Cell ≃ Cell := e.prodCongr (Equiv.refl ℤ)
theorem ce_ap (e : Site ≃ Site) (z : Cell) : ce e z = (e z.1, z.2) := rfl
def Iso (e : Site ≃ Site) : Prop := ∀ z z' : Cell, cdist (ce e z) (ce e z') = cdist z z'
theorem diam_im {e : Site ≃ Site} (h : Iso e) (X : Finset Cell) : cdiam (X.image (ce e)) = cdiam X := by
  unfold cdiam; rw [Finset.sup_image]
  refine Finset.sup_congr rfl fun z _ => ?_
  simp only [Function.comp]; rw [Finset.sup_image]
  exact Finset.sup_congr rfl fun z' _ => h z z'
theorem kap_im {e : Site ≃ Site} (h : Iso e) (d J : ℕ) (A X : Finset Cell) : kap d J (A.image (ce e)) (X.image (ce e)) = kap d J A X := by
  unfold kap; simp only [diam_im h, Finset.image_nonempty]; rw [← Finset.image_inter _ _ (ce e).injective, Finset.card_image_of_injective _ (ce e).injective, Finset.card_image_of_injective _ (ce e).injective]
theorem TT_im {Φ : MPot} {d J : ℕ} {e : Site ≃ Site} (h : Iso e) {A : Finset Cell} {L L' : History} (H : ∀ X, kap d J A X ≠ 0 → Φ (X.image (ce e)) L' [] = Φ X L []) : TT Φ d J (A.image (ce e)) L' = TT Φ d J A L := by
  unfold TT
  rw [← (ce e).finsetCongr.tsum_eq]
  refine tsum_congr fun X => ?_
  have : (ce e).finsetCongr X = X.image (ce e) := by rw [Equiv.finsetCongr_apply, Finset.map_eq_image]; rfl
  rw [this, kap_im h]
  by_cases h0 : kap d J A X = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [H X h0]
theorem kap_le (d J : ℕ) (A X : Finset Cell) : |kap d J A X| ≤ 1 := by
  unfold kap; split_ifs with h
  · rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (by positivity)
  · simp
theorem kap_mem {d J : ℕ} {A X : Finset Cell} (h : kap d J A X ≠ 0) : 4 * cdiam X < min d J ∧ ∃ z ∈ A, z ∈ X := by
  unfold kap at h; split_ifs at h with h1
  · refine ⟨h1.2, ?_⟩
    by_contra hc; push_neg at hc
    have : X ∩ A = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => hc z (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz).1
    rw [this] at h; simp at h
  · exact absurd rfl h
section
variable {ε₀ : ℝ} {Φ : MPot} (hΦ : FHG.PotOkM ε₀ Φ)
include hΦ
theorem TT_union (d J : ℕ) {A B : Finset Cell} (h : Disjoint A B) (L : History) : TT Φ d J (A ∪ B) L = TT Φ d J A L + TT Φ d J B L := by
  have s : ∀ A : Finset Cell, Summable fun X => kap d J A X * Φ X L [] := fun A => FH.P.sum_ok hΦ A L [] _ (kap_le d J A) fun X _ h0 => (kap_mem h0).2
  unfold TT; rw [← (s A).tsum_add (s B)]
  refine tsum_congr fun X => ?_
  rw [← add_mul]; congr 1
  unfold kap; split_ifs
  · rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint (h.mono Finset.inter_subset_right Finset.inter_subset_right)]; push_cast; ring
  · simp
end
/-- the reflection and the period of an axis -/
def rf (ax : Bool) : Site ≃ Site := ⟨reflSite ax, reflSite ax, fun x => by cases ax <;> simp [reflSite], fun x => by cases ax <;> simp [reflSite]⟩
def tr (a : Site) : Site ≃ Site := ⟨fun x => (x.1 + a.1, x.2 + a.2), fun x => (x.1 - a.1, x.2 - a.2), fun x => by simp, fun x => by simp⟩
def pv (d : ℕ) (ax : Bool) : Site := if ax then ((d : ℤ), 0) else (0, (d : ℤ))
theorem iso_rf (ax : Bool) : Iso (rf ax) := fun z z' => by
  
  have k : ∀ a b : ℤ, (-a + b).natAbs = (a - b).natAbs := fun a b => by omega
  cases ax <;> simp [cdist, ce_ap, rf, reflSite, k]
theorem iso_tr (a : Site) : Iso (tr a) := fun z z' => by simp [cdist, ce_ap, tr]
theorem hm_rf (ax : Bool) (h : History) : hmap (rf ax) 0 h = h.grefl ax := by
  unfold hmap History.grefl; congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [tmap, Int.cast_zero, add_zero]; rfl
theorem has_red {d : ℕ} {f : FreeEvent} {x y : Site} (h : redT d x = redT d y) (a a' : Letter) : Has d f x a a' ↔ Has d f y a a' := by unfold Has; rw [h]
theorem red_pv (d : ℕ) (ax : Bool) (x : Site) : redT d (tr (pv d ax) x) = redT d x := by cases ax <;> simp [redT, tr, pv]
section
variable {ε₀ : ℝ} {Φ : MPot} (hΦ : FHG.PotOkM ε₀ Φ) {d J n : ℕ} (hd : 2 ≤ d) {w w' : Word} {ts : Fin n → ℝ} {ev ev' : Fin n → FreeEvent}
/-- supports counted by `kap` over a set of cells near the domain lie in the window -/
theorem near {A X : Finset Cell} (hA : ∀ z ∈ A, (-(d:ℤ) ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-(d:ℤ) ≤ z.1.2 ∧ z.1.2 ≤ d)) (h : kap d J A X ≠ 0) {z : Cell} (hz : z ∈ X) :
    (-(5 * d : ℤ) < 4 * z.1.1 ∧ 4 * z.1.1 < 5 * d) ∧ (-(5 * d : ℤ) < 4 * z.1.2 ∧ 4 * z.1.2 < 5 * d) := by
  obtain ⟨h1, z0, h2, h3⟩ := kap_mem h
  have := hA z0 h2
  have c : cdist z z0 ≤ cdiam X := le_trans (Finset.le_sup (f := fun z' => cdist z z') h3) (Finset.le_sup (f := fun z => X.sup fun z' => cdist z z') hz)
  have c2 : 4 * cdist z z0 < d := by have := min_le_left d J; omega
  unfold cdist at c2
  have c3 := le_trans (le_max_left _ _) (le_max_left (max (z.1.1 - z0.1.1).natAbs (z.1.2 - z0.1.2).natAbs) (z.2 - z0.2).natAbs)
  have c4 := le_trans (le_max_right _ _) (le_max_left (max (z.1.1 - z0.1.1).natAbs (z.1.2 - z0.1.2).natAbs) (z.2 - z0.2).natAbs)
  omega
include hΦ hd
theorem phi_rf (ax : Bool) (D : Dt d J w ts ev) (D' : Dt d J w' ts ev') (R : Rl d (rf ax) w ev w' ev') {A X : Finset Cell} (hA : ∀ z ∈ A, (-(d:ℤ) ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-(d:ℤ) ≤ z.1.2 ∧ z.1.2 ≤ d)) (h : kap d J A X ≠ 0) :
    Φ (X.image (ce (rf ax))) (liftH d J w' (b0 ts ev')) [] = Φ X (liftH d J w (b0 ts ev)) [] := by
  have a := agree_lift hd D D' R (X := X) fun z hz => by
    have := near hA h hz
    unfold winS; cases ax <;> simp only [rf, Equiv.coe_fn_mk, reflSite] <;> simp <;> omega
  rw [hm_rf] at a
  have b := hΦ.refl ax X (liftH d J w (b0 ts ev)) []
  rw [← b]; exact (hΦ.reads _ _ _ _ _ a rfl).symm
theorem phi_tr (ax : Bool) (he : Even d) (D : Dt d J w ts ev) {A X : Finset Cell} (hA : ∀ z ∈ A, (-(d:ℤ) ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-(d:ℤ) ≤ z.1.2 ∧ z.1.2 ≤ d)) (h : kap d J A X ≠ 0) :
    Φ (X.image (ce (tr (pv d ax)))) (liftH d J w (b0 ts ev)) [] = Φ X (liftH d J w (b0 ts ev)) [] := by
  have a := agree_lift hd D D (e := tr (pv d ax)) ⟨fun x => by rw [← D.per, red_pv, D.per], fun i x a a' => has_red (red_pv d ax x) a a', fun _ => rfl⟩ (X := X) fun z hz => by
    have := near hA h hz
    unfold winS; cases ax <;> simp only [tr, pv, Equiv.coe_fn_mk] <;> simp <;> omega
  have b := hΦ.periods (pv d ax) 0 X (liftH d J w (b0 ts ev)) [] (by cases ax <;> simp [pv, he]) (by cases ax <;> simp [pv, he])
  have e1 : shiftCells (pv d ax) 0 X = X.image (ce (tr (pv d ax))) := by unfold shiftCells; refine Finset.image_congr fun z _ => ?_; simp [ce_ap, tr]
  have e2 : (liftH d J w (b0 ts ev)).shift (pv d ax) 0 = hmap (tr (pv d ax)) 0 (liftH d J w (b0 ts ev)) := rfl
  rw [e1, e2] at b
  rw [← b]; exact (hΦ.reads _ _ _ _ _ a rfl).symm
def co (ax : Bool) (x : Site) : ℤ := if ax then x.1 else x.2
omit hΦ hd in
theorem mem_tc (z : Cell) : z ∈ tcells d J ↔ ((0 ≤ z.1.1 ∧ z.1.1 < d) ∧ (0 ≤ z.1.2 ∧ z.1.2 < d)) ∧ 0 ≤ z.2 ∧ z.2 < J := by
  simp [tcells, tbox, Box.sites]
/-- **the potential of the torus is invariant under reflection** -/
theorem PhiT_refl (ax : Bool) (he : Even d) (D : Dt d J w ts ev) (D' : Dt d J w' ts ev') (R : Rl d (rf ax) w ev w' ev') : PhiT Φ d J w' (b0 ts ev') [] = PhiT Φ d J w (b0 ts ev) [] := by
  classical
  rw [PhiT_TT, PhiT_TT]
  let F := tcells d J
  let Z := F.filter fun z => co ax z.1 = 0
  let A := F.filter fun z => ¬ co ax z.1 = 0
  have dj : Disjoint Z A := Finset.disjoint_filter_filter_neg _ _ _
  have un : F = Z ∪ A := (Finset.filter_union_filter_neg_eq _ _).symm
  have bF : ∀ z ∈ F, (-(d:ℤ) ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-(d:ℤ) ≤ z.1.2 ∧ z.1.2 ≤ d) := fun z hz => by have := (mem_tc z).1 hz; omega
  have bZ : ∀ z ∈ Z, (-(d:ℤ) ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-(d:ℤ) ≤ z.1.2 ∧ z.1.2 ≤ d) := fun z hz => bF z (Finset.mem_of_mem_filter z hz)
  have bA : ∀ z ∈ A, (-(d:ℤ) ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-(d:ℤ) ≤ z.1.2 ∧ z.1.2 ≤ d) := fun z hz => bF z (Finset.mem_of_mem_filter z hz)
  have rZ : Z.image (ce (rf ax)) = Z := by
    have k : ∀ z ∈ Z, ce (rf ax) z = z := fun z hz => by
      have := (Finset.mem_filter.1 hz).2
      cases ax <;> simp only [co] at this <;> simp at this <;> simp only [ce_ap, rf, Equiv.coe_fn_mk, reflSite] <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [this]
    ext z; rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [k y hy]; exact hy
    · intro h; exact ⟨z, h, k z h⟩
  have rA : (A.image (ce (rf ax))).image (ce (tr (pv d ax))) = A := by
    have k : ∀ z ∈ A, ce (tr (pv d ax)) (ce (rf ax) z) ∈ A ∧ ce (tr (pv d ax)) (ce (rf ax) (ce (tr (pv d ax)) (ce (rf ax) z))) = z := fun z hz => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
      rw [Finset.mem_filter, mem_tc]
      rw [mem_tc] at h1
      obtain ⟨⟨x, y⟩, t⟩ := z
      cases ax <;> simp only [co] at h2 <;> simp at h2 h1 <;> simp only [ce_ap, rf, tr, pv, co, Equiv.coe_fn_mk, reflSite] <;> simp <;> omega
    rw [Finset.image_image]
    ext z; rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (k y hy).1
    · intro h; exact ⟨_, (k z h).1, (k z h).2⟩
  have brA : ∀ z ∈ A.image (ce (rf ax)), (-(d:ℤ) ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-(d:ℤ) ≤ z.1.2 ∧ z.1.2 ≤ d) := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    have := bA y hy
    cases ax <;> simp only [ce_ap, rf, Equiv.coe_fn_mk, reflSite] <;> simp <;> omega
  rw [show tcells d J = Z ∪ A from un, TT_union hΦ d J dj, TT_union hΦ d J dj]
  congr 1
  · conv_lhs => rw [← rZ]
    exact TT_im (iso_rf ax) fun X h => phi_rf hΦ hd ax D D' R bZ h
  · conv_lhs => rw [← rA]
    rw [TT_im (iso_tr _) fun X h => phi_tr hΦ hd ax he D' brA h]
    exact TT_im (iso_rf ax) fun X h => phi_rf hΦ hd ax D D' R bA h
#print axioms PhiT_refl
end
end FH.R4
