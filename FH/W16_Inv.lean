/-
FH.W16_Inv. The inverse of `W16.merge`: two words with times, sorted into one, measure preserving (`unmerge`). No axioms, no `sorry`.
-/
import FH.W16_Pt
open MeasureTheory FH.AR FH.PD FH.PE
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical
section
variable {A B : Type} [Countable A] [Countable B]
theorem two_meas {Z : Type*} [MeasurableSpace Z] {f : Wd A × Wd B → Z} (h : ∀ (c : Σ n : ℕ, Fin n → A) (c' : Σ n : ℕ, Fin n → B), Measurable fun q : (Fin c.1 → ℝ) × (Fin c'.1 → ℝ) => f (⟨c, q.1⟩, ⟨c', q.2⟩)) : Measurable f := fun s hs => by
  have e : f ⁻¹' s = ⋃ c : Σ n : ℕ, Fin n → A, ⋃ c' : Σ n : ℕ, Fin n → B,
      (Prod.map (Sigma.mk (β := fun c : (Σ n : ℕ, Fin n → A) => (Fin c.1 → ℝ)) c) (Sigma.mk (β := fun c : (Σ n : ℕ, Fin n → B) => (Fin c.1 → ℝ)) c')) '' {q | f (⟨c, q.1⟩, ⟨c', q.2⟩) ∈ s} := by
    ext ⟨⟨c, t⟩, ⟨c', t'⟩⟩
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · exact fun h => ⟨c, c', (t, t'), h, rfl⟩
    · rintro ⟨a, a', q, hq, e⟩; rw [← e]; exact hq
  rw [e]
  exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun c' => ((mk_emb c).prodMap (mk_emb c')).measurableSet_image.2 (h c c' hs)
def uu (p : Wd A × Wd B) : Fin (p.1.1.1 + p.2.1.1) → ℝ := Fin.append p.1.2 p.2.2
def aa (p : Wd A × Wd B) : Fin (p.1.1.1 + p.2.1.1) → A ⊕ B := Fin.append (fun i => .inl (p.1.1.2 i)) (fun i => .inr (p.2.1.2 i))
/-- sorted union -/
def um (p : Wd A × Wd B) : Wd (A ⊕ B) := ⟨⟨p.1.1.1 + p.2.1.1, aa p ∘ Tuple.sort (uu p)⟩, uu p ∘ Tuple.sort (uu p)⟩
theorem um_meas : Measurable (um (A := A) (B := B)) := two_meas fun c c' s hs => by
  let u : (Fin c.1 → ℝ) × (Fin c'.1 → ℝ) → Fin (c.1 + c'.1) → ℝ := fun q => Fin.append q.1 q.2
  let a : Fin (c.1 + c'.1) → A ⊕ B := Fin.append (fun i => .inl (c.2 i)) (fun i => .inr (c'.2 i))
  have mu : ∀ i, Measurable fun q => u q i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [u, Fin.append_left]; exact (measurable_pi_apply i).comp measurable_fst
    · simp only [u, Fin.append_right]; exact (measurable_pi_apply i).comp measurable_snd
  have e : (fun q : (Fin c.1 → ℝ) × (Fin c'.1 → ℝ) => um ((⟨c, q.1⟩, ⟨c', q.2⟩) : Wd A × Wd B)) ⁻¹' s = ⋃ σ : Equiv.Perm (Fin (c.1 + c'.1)), {q | σ = Tuple.sort (u q)} ∩ {q | (⟨⟨c.1 + c'.1, a ∘ σ⟩, u q ∘ σ⟩ : Wd (A ⊕ B)) ∈ s} := by
    ext q; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · exact fun h => ⟨_, rfl, h⟩
    · rintro ⟨σ, rfl, h⟩; exact h
  rw [e]
  refine MeasurableSet.iUnion fun σ => MeasurableSet.inter ?_ ?_
  · have e2 : {q | σ = Tuple.sort (u q)} = ⋂ i, ⋂ j, ⋂ (_ : i < j), {q | u q (σ i) ≤ u q (σ j)} ∩ {q | u q (σ i) = u q (σ j) → σ i < σ j} := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
      rw [Tuple.eq_sort_iff]
      constructor
      · exact fun h i j k => ⟨h.1 k.le, h.2 i j k⟩
      · refine fun h => ⟨fun i j k => ?_, fun i j k => (h i j k).2⟩
        rcases eq_or_lt_of_le k with rfl | k
        · exact le_rfl
        · exact (h i j k).1
    rw [e2]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (measurableSet_le (mu _) (mu _)).inter ?_
    by_cases k : σ i < σ j
    · simp [k]
    · have : {q | u q (σ i) = u q (σ j) → σ i < σ j} = {q | u q (σ i) = u q (σ j)}ᶜ := by ext q; simp [k]
      rw [this]; exact (measurableSet_eq_fun (mu _) (mu _)).compl
  · exact ((mk_m (X := fun c : (Σ n : ℕ, Fin n → A ⊕ B) => Fin c.1 → ℝ) ⟨c.1 + c'.1, a ∘ σ⟩).comp (measurable_pi_lambda _ fun i => mu (σ i))) hs
/-- both words ordered in (0,J), no common time -/
def Two (J : ℕ) (p : Wd A × Wd B) : Prop := p.1.2 ∈ Simp p.1.1.1 J ∧ p.2.2 ∈ Simp p.2.1.1 J ∧ ∀ i k, p.1.2 i ≠ p.2.2 k
theorem um_mem (p : Wd A × Wd B) : (∀ t a, (t, Sum.inl a) ∈ lw (um p) ↔ (t, a) ∈ lw p.1) ∧ ∀ t a, (t, Sum.inr a) ∈ lw (um p) ↔ (t, a) ∈ lw p.2 := by
  have g : ∀ q : ℝ × (A ⊕ B), q ∈ lw (um p) ↔ (∃ i, q = (p.1.2 i, .inl (p.1.1.2 i))) ∨ ∃ i, q = (p.2.2 i, .inr (p.2.1.2 i)) := fun q => by
    unfold lw; rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ : ∃ j, j = Tuple.sort (uu p) i := ⟨_, rfl⟩
      show (∃ _, (uu p (Tuple.sort (uu p) i), aa p (Tuple.sort (uu p) i)) = _) ∨ ∃ _, (uu p (Tuple.sort (uu p) i), aa p (Tuple.sort (uu p) i)) = _
      rw [← hj]; clear hj; unfold uu aa
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · left; exact ⟨j, by rw [Fin.append_left, Fin.append_left]⟩
      · right; exact ⟨j, by rw [Fin.append_right, Fin.append_right]⟩
    · have k : ∀ j : Fin (p.1.1.1 + p.2.1.1), ∃ i, ((um p).2 i, (um p).1.2 i) = (uu p j, aa p j) := fun j =>
        ⟨(Tuple.sort (uu p)).symm j, by
          show (uu p (Tuple.sort (uu p) ((Tuple.sort (uu p)).symm j)), aa p (Tuple.sort (uu p) ((Tuple.sort (uu p)).symm j))) = _
          rw [Equiv.apply_symm_apply]⟩
      unfold uu aa at k
      rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨j, h⟩ := k (Fin.castAdd _ i); rw [Fin.append_left, Fin.append_left] at h; exact ⟨j, h⟩
      · obtain ⟨j, h⟩ := k (Fin.natAdd _ i); rw [Fin.append_right, Fin.append_right] at h; exact ⟨j, h⟩
  constructor
  · intro t a; rw [g]; unfold lw; rw [List.mem_ofFn]
    constructor
    · rintro (⟨i, h⟩ | ⟨i, h⟩)
      · simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact ⟨i, Prod.ext h.1.symm h.2.symm⟩
      · simp at h
    · rintro ⟨i, h⟩; rw [Prod.mk.injEq] at h; exact .inl ⟨i, by rw [← h.1, ← h.2]⟩
  · intro t a; rw [g]; unfold lw; rw [List.mem_ofFn]
    constructor
    · rintro (⟨i, h⟩ | ⟨i, h⟩)
      · simp at h
      · simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact ⟨i, Prod.ext h.1.symm h.2.symm⟩
    · rintro ⟨i, h⟩; rw [Prod.mk.injEq] at h; exact .inr ⟨i, by rw [← h.1, ← h.2]⟩
theorem um_simp {J : ℕ} {p : Wd A × Wd B} (h : Two J p) : (um p).2 ∈ Simp (um p).1.1 J := by
  let u : Fin (p.1.1.1 + p.2.1.1) → ℝ := Fin.append p.1.2 p.2.2
  have inj : Function.Injective u := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [u, Fin.append_left, Fin.append_right] <;> intro e
    · rw [h.1.2.injective e]
    · exact absurd e (h.2.2 i j)
    · exact absurd e.symm (h.2.2 j i)
    · rw [h.2.1.2.injective e]
  have rg : ∀ i, 0 < u i ∧ u i < J := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [u, Fin.append_left]; exact h.1.1 i
    · simp only [u, Fin.append_right]; exact h.2.1.1 i
  exact ⟨fun i => rg _, (Tuple.monotone_sort u).strictMono_of_injective (inj.comp (Tuple.sort u).injective)⟩
theorem lw_inj {A : Type} {w w' : Wd A} (h : lw w = lw w') : w = w' := by
  obtain ⟨⟨n, l⟩, t⟩ := w; obtain ⟨⟨n', l'⟩, t'⟩ := w'
  have h := List.ofFn_inj'.1 h
  obtain rfl : n = n' := congrArg Sigma.fst h
  have h := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  obtain rfl : l = l' := funext fun k => congrArg Prod.snd (congrFun h k)
  obtain rfl : t = t' := funext fun k => congrArg Prod.fst (congrFun h k)
  rfl
/-- time number i, or z -/
def tm (z : ℝ) (i : ℕ) (w : Wd A) : ℝ := if h : i < w.1.1 then w.2 ⟨i, h⟩ else z
theorem tm_meas (z : ℝ) (i : ℕ) : Measurable (tm (A := A) z i) := sg_meas fun c => by
  by_cases h : i < c.1
  · have : (fun u : Fin c.1 → ℝ => tm (A := A) z i ⟨c, u⟩) = fun u => u ⟨i, h⟩ := funext fun u => dif_pos h
    rw [this]; exact measurable_pi_apply _
  · have : (fun u : Fin c.1 → ℝ => tm (A := A) z i ⟨c, u⟩) = fun u => z := funext fun u => dif_neg h
    rw [this]; exact measurable_const
theorem two_set (J : ℕ) : MeasurableSet {p : Wd A × Wd B | Two J p} := by
  have s1 : ∀ {A : Type}, MeasurableSet {w : Wd A | w.2 ∈ Simp w.1.1 J} := sg_set fun c => simp_meas c.1 J
  have e : {p : Wd A × Wd B | Two J p} = (Prod.fst ⁻¹' {w : Wd A | w.2 ∈ Simp w.1.1 J}) ∩ (Prod.snd ⁻¹' {w : Wd B | w.2 ∈ Simp w.1.1 J}) ∩ ⋂ i : ℕ, ⋂ k : ℕ, {p | tm (-1) i p.1 = tm (-2) k p.2}ᶜ := by
    ext p; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff]
    unfold Two; rw [← and_assoc]; refine and_congr_right fun h => ?_
    constructor
    · intro q i k; unfold tm; split_ifs with a c c
      · exact q _ _
      · have := (h.1.1 ⟨i, a⟩).1; intro e; linarith
      · have := (h.2.1 ⟨k, c⟩).1; intro e; linarith
      · norm_num
    · intro q i k; have := q i k; unfold tm at this; rwa [dif_pos i.2, dif_pos k.2] at this
  rw [e]
  exact ((measurable_fst s1).inter (measurable_snd s1)).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
    (measurableSet_eq_fun ((tm_meas _ i).comp measurable_fst) ((tm_meas _ k).comp measurable_snd)).compl)
/-- **the inverse** -/
theorem unmerge (J : ℕ) : MeasurePreserving (um (A := A) (B := B)) ((WM A J).prod (WM B J)) (WM (A ⊕ B) J) ∧ ∀ᵐ p ∂(WM A J).prod (WM B J), Two J p := by
  obtain ⟨S, hS, h⟩ := merge (A := A) (B := B) J
  constructor
  · refine ⟨um_meas, ?_⟩
    rw [← hS.map_eq, Measure.map_map um_meas hS.measurable]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    refine (WM_simp (A ⊕ B) J).mono fun w hw => ?_
    obtain ⟨h1, h2, m1, m2⟩ := h w hw
    have t : Two J (S w) := ⟨h1, h2, fun i k e => by
      have a1 := (m1 ((S w).1.2 i) ((S w).1.1.2 i)).2 (List.mem_ofFn.2 ⟨i, rfl⟩)
      have a2 := (m2 ((S w).2.2 k) ((S w).2.1.2 k)).2 (List.mem_ofFn.2 ⟨k, rfl⟩)
      obtain ⟨j, e1⟩ := List.mem_ofFn.1 a1; obtain ⟨j', e2⟩ := List.mem_ofFn.1 a2
      rw [Prod.mk.injEq] at e1 e2
      have : j = j' := hw.2.injective (e1.1.trans (e.trans e2.1.symm))
      rw [this, e2.2] at e1; exact Sum.inr_ne_inl e1.2⟩
    refine lw_inj (inc_ext (lw_inc (um_simp t).2) (lw_inc hw.2) fun ⟨r, z⟩ => ?_)
    cases z with
    | inl z => exact ((um_mem (S w)).1 r z).trans (m1 r z).symm
    | inr z => exact ((um_mem (S w)).2 r z).trans (m2 r z).symm
  · rw [← hS.map_eq, ae_map_iff hS.measurable.aemeasurable (two_set J)]
    refine (WM_simp (A ⊕ B) J).mono fun w hw => ?_
    obtain ⟨h1, h2, m1, m2⟩ := h w hw
    exact ⟨h1, h2, fun i k e => by
      have a1 := (m1 ((S w).1.2 i) ((S w).1.1.2 i)).2 (List.mem_ofFn.2 ⟨i, rfl⟩)
      have a2 := (m2 ((S w).2.2 k) ((S w).2.1.2 k)).2 (List.mem_ofFn.2 ⟨k, rfl⟩)
      obtain ⟨j, e1⟩ := List.mem_ofFn.1 a1; obtain ⟨j', e2⟩ := List.mem_ofFn.1 a2
      rw [Prod.mk.injEq] at e1 e2
      have : j = j' := hw.2.injective (e1.1.trans (e.trans e2.1.symm))
      rw [this, e2.2] at e1; exact Sum.inr_ne_inl e1.2⟩
end
end FH.W16
#print axioms FH.W16.unmerge
