/-
FH.HX_Lo: supports of spin operators for Lemma I.15: `Lo X A` (A commutes with every one-site operator off `X`), commuting for disjoint supports,
the bracket with `H_X`, translates.
-/
import FH.HX_I14
import FH.HX_I7
import FH.HX_Fam

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section Gen
variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
/-- `A` is supported in `X` -/
def Lo (X : Finset S) (A : Matrix (S → V) (S → V) ℂ) : Prop := ∀ x ∉ X, ∀ O : Matrix V V ℂ, A * emb x O = emb x O * A
variable {X Y : Finset S} {A B : Matrix (S → V) (S → V) ℂ}
lemma Lo.mono (h : Lo X A) (hY : X ⊆ Y) : Lo Y A := fun x hx => h x fun h' => hx (hY h')
lemma Lo.one : Lo X (1 : Matrix (S → V) (S → V) ℂ) := fun x _ O => by rw [one_mul, mul_one]
lemma Lo.zero : Lo X (0 : Matrix (S → V) (S → V) ℂ) := fun x _ O => by rw [zero_mul, mul_zero]
lemma Lo.add (h : Lo X A) (h' : Lo X B) : Lo X (A + B) := fun x hx O => by rw [add_mul, mul_add, h x hx, h' x hx]
lemma Lo.sub (h : Lo X A) (h' : Lo X B) : Lo X (A - B) := fun x hx O => by rw [sub_mul, mul_sub, h x hx, h' x hx]
lemma Lo.smul (h : Lo X A) (c : ℂ) : Lo X (c • A) := fun x hx O => by rw [smul_mul_assoc, mul_smul_comm, h x hx]
lemma Lo.mul (h : Lo X A) (h' : Lo X B) : Lo X (A * B) := fun x hx O => by rw [mul_assoc, h' x hx, ← mul_assoc, h x hx, mul_assoc]
lemma Lo.star (h : Lo X A) : Lo X Aᴴ := fun x hx O => by
  have := congrArg conjTranspose (h x hx Oᴴ); rw [conjTranspose_mul, conjTranspose_mul, emb_star', conjTranspose_conjTranspose] at this; exact this.symm
lemma Lo.sum {ι : Type*} (s : Finset ι) {F : ι → Matrix (S → V) (S → V) ℂ} (h : ∀ i ∈ s, Lo X (F i)) : Lo X (∑ i ∈ s, F i) := fun x hx O => by
  rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => h i hi x hx O
lemma Lo.emb {x : S} (h : x ∈ X) (O : Matrix V V ℂ) : Lo X (HI.emb x O) := fun y hy O' => emb_cm (fun e => hy (by rw [← e]; exact h)) O O'
lemma Lo.fcal (h : Lo X A) (hA : Herm A) (f : ℝ → ℂ) : Lo X (HI.fcal A f) := fun x hx O => fcal_comm hA f (h x hx O)
lemma Lo.brk (h : Lo X A) (h' : Lo X B) : Lo X (HI.brk A B) := (h.mul h').sub (h'.mul h)

/-- product over the sites off `X` -/
def offP (X : Finset S) (c d : S → V) (F : Finset S) : S → Matrix V V ℂ := fun x => if x ∈ F then fun a b => if a = c x ∧ b = d x then 1 else 0 else 1
lemma Lo.offP (h : Lo X A) (c d : S → V) (F : Finset S) : Disjoint X F → A * prodEmb (offP X c d F) = prodEmb (offP X c d F) * A := by
  classical
  induction F using Finset.induction with
  | empty => intro _; have : (HX.offP X c d ∅) = fun _ => (1 : Matrix V V ℂ) := by funext x; simp [HX.offP]
             rw [this]; have o : prodEmb (fun _ : S => (1 : Matrix V V ℂ)) = 1 := prodEmb_one; rw [o, mul_one, one_mul]
  | insert x F hx ih =>
    intro hd
    rw [Finset.disjoint_insert_right] at hd
    have e : prodEmb (HX.offP X c d (insert x F)) = HI.emb x (fun a b => if a = c x ∧ b = d x then 1 else 0) * prodEmb (HX.offP X c d F) := by
      unfold HI.emb; refine Eq.trans ?_ (prodEmb_mul _ _).symm; congr 1; funext y
      by_cases hy : y = x
      · subst hy; simp [HX.offP, hx]
      · simp [HX.offP, hy]
    rw [e, ← mul_assoc, h x hd.1, mul_assoc, ih hd.2, mul_assoc]
lemma offP_ap (c d s s' : S → V) : prodEmb (offP X c d Xᶜ) s s' = if (∀ x ∈ X, s x = s' x) ∧ (∀ x ∉ X, s x = c x ∧ s' x = d x) then 1 else 0 := by
  unfold prodEmb
  split_ifs with h
  · refine Finset.prod_eq_one fun x _ => ?_
    unfold offP; by_cases hx : x ∈ X
    · rw [if_neg (by simpa using hx), h.1 x hx, one_apply_eq]
    · simp [hx, h.2 x hx]
  · by_contra hne
    refine h ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := Finset.prod_ne_zero_iff.mp hne x (Finset.mem_univ _); unfold offP at this; simp [hx, one_apply] at this; exact this
    · have := Finset.prod_ne_zero_iff.mp hne x (Finset.mem_univ _); unfold offP at this; simp [hx] at this; exact this
/-- entries depend on the part in `X` only -/
lemma Lo.entry (h : Lo X A) (u v u' v' : S → V) (h1 : ∀ x ∈ X, u x = u' x ∧ v x = v' x) (h2 : ∀ x ∉ X, u x = v x ∧ u' x = v' x) : A u v = A u' v' := by
  have k := congrFun (congrFun (h.offP u u' Xᶜ (by exact disjoint_compl_right)) u) v'
  rw [mul_apply, mul_apply] at k
  simp only [offP_ap] at k
  rw [Finset.sum_eq_single v, Finset.sum_eq_single u'] at k
  · rw [if_pos ⟨fun x hx => (h1 x hx).2, fun x hx => ⟨(h2 x hx).1.symm, (h2 x hx).2.symm⟩⟩, if_pos ⟨fun x hx => (h1 x hx).1, fun x hx => by simp⟩, mul_one, one_mul] at k; exact k
  · intro t _ ht; rw [if_neg, zero_mul]; rintro ⟨a, b⟩; refine ht (funext fun x => ?_)
    by_cases hx : x ∈ X
    · rw [← a x hx, (h1 x hx).1]
    · exact (b x hx).2
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro t _ ht; rw [if_neg, mul_zero]; rintro ⟨a, b⟩; refine ht (funext fun x => ?_)
    by_cases hx : x ∈ X
    · rw [a x hx, (h1 x hx).2]
    · rw [(b x hx).1, (h2 x hx).1]
  · intro h; exact absurd (Finset.mem_univ _) h
/-- entries vanish unless the configurations agree off `X` -/
lemma Lo.van (h : Lo X A) (u v : S → V) {x : S} (hx : x ∉ X) (hne : u x ≠ v x) : A u v = 0 := by
  have k := congrFun (congrFun (h x hx (fun a b => if a = u x ∧ b = u x then 1 else 0)) u) v
  rw [mul_apply, mul_apply, Finset.sum_eq_zero, Finset.sum_eq_single u] at k
  · rw [emb_ap] at k; simp at k; exact k.symm
  · intro t _ ht; rw [emb_ap]; split_ifs with h1 h2
    · exact absurd (funext fun y => by by_cases hy : y = x; · rw [hy, h2.2]
                                       · exact (h1 y hy).symm) ht
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro t _; rw [emb_ap]; split_ifs with h1 h2
    · exact absurd h2.2.symm hne
    all_goals simp
/-- **disjoint supports commute** -/
theorem Lo.comm (h : Lo X A) (h' : Lo Y B) (hd : Disjoint X Y) : A * B = B * A := by
  classical
  ext s t
  by_cases hst : ∀ x, x ∉ X → x ∉ Y → s x = t x
  · let m : S → V := fun x => if x ∈ X then t x else s x
    let m' : S → V := fun x => if x ∈ Y then t x else s x
    have e1 : (A * B) s t = A s m * B m t := by
      rw [mul_apply]; refine Finset.sum_eq_single m (fun u _ hu => ?_) fun h => absurd (Finset.mem_univ _) h
      by_contra hne; have a := left_ne_zero_of_mul hne; have b := right_ne_zero_of_mul hne
      refine hu (funext fun x => ?_); show _ = if x ∈ X then t x else s x
      split_ifs with hx
      · by_contra hc; exact b (h'.van _ _ (Finset.disjoint_left.mp hd hx) hc)
      · by_contra hc; exact a (h.van _ _ hx (Ne.symm hc))
    have e2 : (B * A) s t = B s m' * A m' t := by
      rw [mul_apply]; refine Finset.sum_eq_single m' (fun u _ hu => ?_) fun h => absurd (Finset.mem_univ _) h
      by_contra hne; have a := left_ne_zero_of_mul hne; have b := right_ne_zero_of_mul hne
      refine hu (funext fun x => ?_); show _ = if x ∈ Y then t x else s x
      split_ifs with hx
      · by_contra hc; exact b (h.van _ _ (Finset.disjoint_right.mp hd hx) hc)
      · by_contra hc; exact a (h'.van _ _ hx (Ne.symm hc))
    have a1 : A s m = A m' t := h.entry _ _ _ _ (fun x hx => ⟨by simp [m', Finset.disjoint_left.mp hd hx], by simp [m, hx]⟩) fun x hx => ⟨by simp [m, hx], by
      by_cases hy : x ∈ Y
      · simp [m', hy]
      · simp [m', hy, hst x hx hy]⟩
    have b1 : B m t = B s m' := h'.entry _ _ _ _ (fun x hx => ⟨by simp [m, Finset.disjoint_right.mp hd hx], by simp [m', hx]⟩) fun x hx => ⟨by
      by_cases hy : x ∈ X
      · simp [m, hy]
      · simp [m, hy, hst x hy hx], by simp [m', hx]⟩
    rw [e1, e2, a1, b1, mul_comm]
  · push_neg at hst; obtain ⟨x, hx, hy, hne⟩ := hst
    have hu : x ∉ X ∪ Y := by simp [hx, hy]
    rw [((h.mono Finset.subset_union_left).mul (h'.mono Finset.subset_union_right)).van s t hu hne, ((h'.mono Finset.subset_union_right).mul (h.mono Finset.subset_union_left)).van s t hu hne]
end Gen

/-! ## the torus -/
section Tor
variable {L : ℕ} [NeZero L] {X Y : Finset (Site L)} {A B : SOp L}
/-- edge term of `H_X` -/
def he (e : Link L) : SOp L := -((1/2:ℂ) • ((bS L e.fst)ᴴ * bS L e.snd + (bS L e.snd)ᴴ * bS L e.fst))
lemma HX_he : HX L = ∑ e : Link L, he e := by unfold HX Exch he; rw [Finset.smul_sum, Finset.sum_neg_distrib]
lemma bS_lo {x : Site L} (h : x ∈ X) : Lo X (bS L x) := Lo.emb h _
lemma he_lo (e : Link L) : Lo e.set (he e) := by
  have a : Lo e.set (bS L e.fst) := bS_lo (by simp [Link.set]); have b : Lo e.set (bS L e.snd) := bS_lo (by simp [Link.set])
  have := ((a.star.mul b).add (b.star.mul a)).smul (-(1/2:ℂ)); unfold he; rwa [neg_smul] at this
lemma bS_le (x : Site L) : opN (bS L x) ≤ 1 := by
  refine opN_le zero_le_one fun v => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have e : ∀ s : Spin L, ‖act (bS L x) v s‖^2 = if s x = false then ‖v (Function.update s x true)‖^2 else 0 := fun s => by
    rw [act_apply]
    by_cases h : s x = false
    · rw [if_pos h, Finset.sum_eq_single (Function.update s x true)]
      · unfold bS; rw [emb_ap, if_pos fun y hy => by rw [Function.update_of_ne hy]]; simp [h]
      · intro t _ ht; unfold bS; rw [emb_ap]; split_ifs with h1 h2
        · exact absurd (funext fun y => by by_cases hy : y = x; · rw [hy, h2.2]; simp
                                           · rw [Function.update_of_ne hy, h1 y hy]) ht
        all_goals simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg h, Finset.sum_eq_zero]; · simp
      intro t _; unfold bS; rw [emb_ap]; simp [h]
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.sum_filter]
  rw [← Finset.sum_image (f := fun s => ‖v s‖^2) (s := Finset.univ.filter fun s : Spin L => s x = false) (g := fun s => Function.update s x true)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  · intro s hs t ht hst
    funext y; by_cases hy : y = x
    · rw [hy, (Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp ht).2]
    · have := congrFun hst y; simpa [Function.update_of_ne hy] using this
lemma he_le (e : Link L) : opN (he e) ≤ 1 := by
  unfold he; refine (opN_neg _).trans ((opN_smul' _ _).trans ?_)
  have a := (opN_mul (bS L e.fst)ᴴ (bS L e.snd)).trans (mul_le_mul ((opN_star_le _).trans (bS_le _)) (bS_le _) (opN_nonneg _) zero_le_one)
  have b := (opN_mul (bS L e.snd)ᴴ (bS L e.fst)).trans (mul_le_mul ((opN_star_le _).trans (bS_le _)) (bS_le _) (opN_nonneg _) zero_le_one)
  have := opN_add ((bS L e.fst)ᴴ * bS L e.snd) ((bS L e.snd)ᴴ * bS L e.fst)
  norm_num; linarith
/-- edges that meet `X` -/
def eX' (X : Finset (Site L)) : Finset (Link L) := Finset.univ.filter fun e => ¬ Disjoint e.set X
lemma eX_card (X : Finset (Site L)) : ((eX' X).card : ℝ) ≤ 4 * X.card := by
  have h1 : ((eX' X).card : ℝ) ≤ ∑ e : Link L, ∑ x ∈ X, (if x ∈ e.set then (1:ℝ) else 0) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, eX', Finset.sum_filter]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases h : ¬ Disjoint e.set X
    · rw [if_pos h]; obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h
      have := Finset.single_le_sum (f := fun x => if x ∈ e.set then (1:ℝ) else 0) (fun _ _ => by positivity) hx'
      simp only [hx, if_true] at this; simpa using this
    · rw [if_neg h]; exact Finset.sum_nonneg fun _ _ => by positivity
  rw [Finset.sum_comm] at h1
  refine h1.trans ((Finset.sum_le_sum fun x _ => edges_at x zero_le_one).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; linarith
/-- one-step neighbourhood -/
def nb (X : Finset (Site L)) : Finset (Site L) := X ∪ (eX' X).biUnion Link.set
lemma nb_sub (X : Finset (Site L)) : X ⊆ nb X := Finset.subset_union_left
lemma nb_e {e : Link L} (h : e ∈ eX' X) : e.set ⊆ nb X := (Finset.subset_biUnion_of_mem Link.set h).trans Finset.subset_union_right
lemma nb_mono (h : X ⊆ Y) : nb X ⊆ nb Y := Finset.union_subset_union h (Finset.biUnion_subset_biUnion_of_subset_left _ fun e he => by
  simp only [eX', Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact fun hd => he (Finset.disjoint_of_subset_right h hd))
lemma nb_card (X : Finset (Site L)) : (nb X).card ≤ 9 * X.card := by
  have h := eX_card X
  have h' : (eX' X).card ≤ 4 * X.card := by exact_mod_cast h
  have h2 : ((eX' X).biUnion Link.set).card ≤ (eX' X).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun e _ => set_card e
  have := Finset.card_union_le X ((eX' X).biUnion Link.set)
  unfold nb; omega
/-- the bracket with `H_X` -/
def DD (A : SOp L) : SOp L := brk (HX L) A
lemma DD_eq (h : Lo X A) : DD A = ∑ e ∈ eX' X, brk (he e) A := by
  unfold DD; rw [HX_he, brk_suml, eX', Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hd : ¬ Disjoint e.set X
  · rw [if_pos hd]
  · rw [if_neg hd]; push_neg at hd; unfold brk; rw [(he_lo e).comm h hd, sub_self]
lemma DD_lo (h : Lo X A) : Lo (nb X) (DD A) := by
  rw [DD_eq h]; exact Lo.sum _ fun e he' => ((he_lo e).mono (nb_e he')).brk (h.mono (nb_sub X))
lemma DD_le (h : Lo X A) : opN (DD A) ≤ 8 * X.card * opN A := by
  rw [DD_eq h]; refine (opN_sum _ _).trans ((Finset.sum_le_sum fun e _ => (brk_opN _ _).trans (show _ ≤ 2 * opN A from ?_)).trans ?_)
  · have := he_le e; have := opN_nonneg A; nlinarith
  · rw [Finset.sum_const, nsmul_eq_mul]; have := eX_card X; have := opN_nonneg A; nlinarith
lemma DD_sub (A B : SOp L) : DD (A - B) = DD A - DD B := by unfold DD brk; rw [mul_sub, sub_mul]; abel
lemma DD_add (A B : SOp L) : DD (A + B) = DD A + DD B := by unfold DD brk; rw [mul_add, add_mul]; abel
lemma DD_smul (c : ℂ) (A : SOp L) : DD (c • A) = c • DD A := by unfold DD brk; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
lemma DD_mul (A B : SOp L) : DD (A * B) = DD A * B + A * DD B := by unfold DD brk; rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]; abel
lemma DD_star (A : SOp L) : DD Aᴴ = -(DD A)ᴴ := by
  unfold DD brk; rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, show (HX L)ᴴ = HX L from HX_h]; abel
lemma DD_one : DD (1 : SOp L) = 0 := by unfold DD brk; rw [mul_one, one_mul, sub_self]

/-! ## translates -/
def sh (a : Site L) (A : SOp L) : SOp L := A.submatrix (fun s x => s (x + a)) (fun s x => s (x + a))
lemma sh_ex {σ : SOp L} (h : TransInv σ) (a : Site L) (A : SOp L) : ex σ (sh a A) = ex σ A := ex_perm (Equiv.addRight a) (h a) A
lemma sh_emb (a x : Site L) (O : Matrix Bool Bool ℂ) : sh a (emb x O) = emb (x + a) O := emb_perm (Equiv.addRight a) x O
def spE (a : Site L) : Spin L ≃ Spin L where
  toFun s x := s (x + a)
  invFun s x := s (x - a)
  left_inv s := by funext x; simp
  right_inv s := by funext x; simp
lemma sh_mul (a : Site L) (A B : SOp L) : sh a (A * B) = sh a A * sh a B := (submatrix_mul_equiv A B (spE a) (spE a) (spE a)).symm
lemma sh_add (a : Site L) (A B : SOp L) : sh a (A + B) = sh a A + sh a B := rfl
lemma sh_sub (a : Site L) (A B : SOp L) : sh a (A - B) = sh a A - sh a B := rfl
lemma sh_smul (a : Site L) (c : ℂ) (A : SOp L) : sh a (c • A) = c • sh a A := rfl
lemma sh_star (a : Site L) (A : SOp L) : sh a Aᴴ = (sh a A)ᴴ := rfl
lemma sh_one (a : Site L) : sh a (1 : SOp L) = 1 := submatrix_one_equiv (spE a)
lemma sh_sum {ι : Type*} (a : Site L) (s : Finset ι) (F : ι → SOp L) : sh a (∑ i ∈ s, F i) = ∑ i ∈ s, sh a (F i) := by
  ext u v; simp only [sh, submatrix_apply, Matrix.sum_apply]
lemma sh_bS (a x : Site L) : sh a (bS L x) = bS L (x + a) := sh_emb a x _
lemma sh_HX (a : Site L) : sh a (HX L) = HX L := by
  rw [HX_he, sh_sum, ← Equiv.sum_comp (Equiv.prodCongr (Equiv.addRight a) (Equiv.refl Bool)) (fun e : Link L => he e)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h2 : e.1 + e1 L e.2 + a = e.1 + a + e1 L e.2 := by abel
  show -((1/2:ℂ) • (sh a ((bS L e.fst)ᴴ * bS L e.snd + (bS L e.snd)ᴴ * bS L e.fst))) = he (e.1 + a, e.2)
  rw [sh_add, sh_mul, sh_mul, sh_star, sh_star, sh_bS, sh_bS]; unfold he Link.fst Link.snd; rw [h2]
lemma sh_lo (h : Lo X A) (a : Site L) : Lo (X.image (· + a)) (sh a A) := fun x hx O => by
  have : x - a ∉ X := fun h' => hx (Finset.mem_image.mpr ⟨x - a, h', by simp⟩)
  have := congrArg (sh a) (h _ this O); rw [sh_mul, sh_mul, sh_emb, sub_add_cancel] at this; exact this

/-- **many separated translates**: the differences avoid `Z - Z` -/
theorem packing {Z : Finset (Site L)} (hZ : Z.Nonempty) : ∃ J : Finset (Site L), (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Z.image (· + i)) (Z.image (· + j))) ∧ Nn L ≤ J.card * (Z.card:ℝ)^2 := by
  classical
  let P : Finset (Site L) → Prop := fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Z.image (· + i)) (Z.image (· + j))
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card ⟨∅, by simp [P]⟩
  rw [Finset.mem_filter] at hJ
  refine ⟨J, hJ.2, ?_⟩
  have cov : (Finset.univ : Finset (Site L)) ⊆ J.biUnion fun j => (Z ×ˢ Z).image fun p => j + p.1 - p.2 := fun x _ => by
    rw [Finset.mem_biUnion]
    obtain ⟨z, hz⟩ := hZ
    by_cases hx : x ∈ J
    · exact ⟨x, hx, Finset.mem_image.mpr ⟨(z,z), Finset.mk_mem_product hz hz, by simp⟩⟩
    · by_contra hc; push_neg at hc
      have key : ∀ j ∈ J, Disjoint (Z.image (· + x)) (Z.image (· + j)) := fun j hj => by
        rw [Finset.disjoint_left]; rintro u hu hu'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hu'
        refine hc j hj (Finset.mem_image.mpr ⟨(b,a), Finset.mk_mem_product hb ha, ?_⟩)
        have : b + j = a + x := hab
        show j + b - a = x; rw [add_comm, this]; abel
      have : P (insert x J) := fun i hi j hj hij => by
        rcases Finset.mem_insert.mp hi with hi | hi <;> rcases Finset.mem_insert.mp hj with hj | hj
        · exact absurd (hi.trans hj.symm) hij
        · rw [hi]; exact key j hj
        · rw [hj]; exact (key i hi).symm
        · exact hJ.2 i hi j hj hij
      have := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩); rw [Finset.card_insert_of_notMem hx] at this; omega
  have h1 := (Finset.card_le_card cov).trans (Finset.card_biUnion_le_card_mul _ _ (Z.card * Z.card) fun j _ => Finset.card_image_le.trans (Finset.card_product Z Z).le)
  have h2 : (Finset.univ : Finset (Site L)).card = L^2 := by rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; ring
  rw [h2] at h1; unfold Nn; have : ((L^2 : ℕ):ℝ) ≤ ((J.card * (Z.card * Z.card) : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at this; rw [sq (Z.card:ℝ)]; linarith
end Tor
#print axioms Lo.comm
#print axioms packing
end FH.HX
