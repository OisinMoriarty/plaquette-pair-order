/-
FH.W15_Ins. Insertions into a two-time kernel. `insK V σ g`: the operator `g` at time `σ`, active for `s ≤ σ < t`. `insW K0 m A τ`: all
insertions, one after another. `lord_ins`: the lexicographic ordered trace is the trace of this kernel over `[0,β+1)`, the evolution being
frozen after `β`. `ins_chain`: ordered further insertions give the ordered product `ck`. `cube_simp`: from the cube to ordered times.
No axioms, no `sorry`.
-/
import FH.W15_Dys2
import FH.W15_Zex
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
noncomputable section
namespace FH.W15
open Classical FH.V84T FH.V84Z
open FH.AR (Simp simp_meas)

section ring
variable {R : Type*} [Ring R]
def insK (V : ℝ → ℝ → R) (σ : ℝ) (g : R) (t s : ℝ) : R := if s ≤ σ ∧ σ < t then V t σ * g * V σ s else V t s
def insW (K0 : ℝ → ℝ → R) : (m : ℕ) → (Fin m → R) → (Fin m → ℝ) → ℝ → ℝ → R
  | 0, _, _ => K0
  | m+1, A, τ => insK (insW K0 m (Fin.init A) (Fin.init τ)) (τ (Fin.last m)) (A (Fin.last m))

theorem app_init {α : Type*} {a : ℕ} {N : ℕ} (x : Fin a → α) (r : Fin (N+1) → α) :
    (Fin.init (n := a+N) (α := fun _ => α) (Fin.append (m := a) (n := N+1) x r) : Fin (a+N) → α) = Fin.append x (Fin.init r) := by
  funext p
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · rw [Fin.append_left]
    show Fin.append x r (Fin.castAdd (N+1) i) = _
    rw [Fin.append_left]
  · rw [Fin.append_right]
    show Fin.append x r (Fin.natAdd a j.castSucc) = _
    rw [Fin.append_right]; rfl
theorem app_last {α : Type*} {a : ℕ} {N : ℕ} (x : Fin a → α) (r : Fin (N+1) → α) : Fin.append x r (Fin.last (a+N)) = r (Fin.last N) := by
  show Fin.append x r (Fin.natAdd a (Fin.last N)) = _
  rw [Fin.append_right]
theorem app_zero {α : Type*} {a : ℕ} (x : Fin a → α) (r : Fin 0 → α) : (Fin.append x r : Fin (a+0) → α) = x :=
  funext fun p => Fin.append_left x r p

theorem ins_late (K0 : ℝ → ℝ → R) {a : ℕ} (B : Fin a → R) (b : Fin a → ℝ) (P : ℝ → R) (N : ℕ) (r : Fin N → ℝ) {t s : ℝ} (h : ∀ j, r j < s) :
    insW K0 (a+N) (Fin.append B fun j => P (r j)) (Fin.append b r) t s = insW K0 a B b t s := by
  induction N with
  | zero => rw [app_zero, app_zero]; rfl
  | succ N ih =>
    show insK (insW K0 (a+N) (Fin.init (Fin.append (m := a) (n := N+1) B fun j => P (r j))) (Fin.init (Fin.append (m := a) (n := N+1) b r))) (Fin.append (m := a) (n := N+1) b r (Fin.last (a+N))) _ t s = _
    rw [app_init, app_init, app_last, insK, if_neg fun h' => absurd (h (Fin.last N)) (not_lt.2 h'.1)]
    exact ih (Fin.init r) fun j => h j.castSucc

/-- the ordered product of `N` copies of one letter (as `ck` with one letter) -/
theorem ins_chain (K0 : ℝ → ℝ → R) {a : ℕ} (B : Fin a → R) (b : Fin a → ℝ) (P : ℝ → R) (N : ℕ)
    (r : Fin (N+1) → ℝ) (hr : StrictMono r) (h0 : ∀ j, 0 ≤ r j) {t : ℝ} (ht : ∀ j, r j < t) :
    insW K0 (a+(N+1)) (Fin.append B fun j => P (r j)) (Fin.append b r) t 0 = insW K0 a B b t (r (Fin.last N)) * P (r (Fin.last N)) *
      insW K0 (a+N) (Fin.append B fun j => P (Fin.init r j)) (Fin.append b (Fin.init r)) (r (Fin.last N)) 0 := by
  have lt : ∀ j : Fin N, r j.castSucc < r (Fin.last N) := fun j => hr (Fin.castSucc_lt_last j)
  show insK (insW K0 (a+N) (Fin.init (Fin.append (m := a) (n := N+1) B fun j => P (r j))) (Fin.init (Fin.append (m := a) (n := N+1) b r))) (Fin.append (m := a) (n := N+1) b r (Fin.last (a+N)))
    (Fin.append (m := a) (n := N+1) B (fun j => P (r j)) (Fin.last (a+N))) t 0 = _
  rw [app_init, app_init, app_last, app_last, insK, if_pos ⟨h0 _, ht _⟩]
  have e1 := ins_late K0 B b P N (Fin.init r) (t := t) (s := r (Fin.last N)) lt
  rw [← e1]; rfl
end ring

/-! ## the ordered trace -/
variable {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ}
/-- time clipped to `[0,β]` -/
def cl (β t : ℝ) : ℝ := max 0 (min t β)
theorem cl_id {β t : ℝ} (h0 : 0 ≤ t) (h : t ≤ β) : cl β t = t := by unfold cl; rw [min_eq_left h, max_eq_right h0]
def V0 (β : ℝ) (Y : Matrix n n ℂ) (t s : ℝ) : Matrix n n ℂ := gexp (cl β t - cl β s) Y

theorem prodz_app (l l' : List (Matrix n n ℂ × ℝ)) : prodz Y (l ++ l') = prodz Y l * prodz Y l' := by simp [prodz]

theorem ins_list (hY : Herm Y) {β : ℝ} (m : ℕ) (A : Fin m → Matrix n n ℂ) (τ : Fin m → ℝ) (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ β) (t s : ℝ) (hst : s ≤ t) :
    ∃ l : List (Fin m), l.Pairwise (fun i j => key τ i < key τ j) ∧ (∀ i, i ∈ l ↔ s ≤ τ i ∧ τ i < t) ∧
      insW (V0 β Y) m A τ t s = gexp (cl β t) Y * prodz Y (l.map fun i => (A i, τ i)) * gexp (-(cl β s)) Y := by
  induction m generalizing t s with
  | zero => exact ⟨[], List.Pairwise.nil, fun i => i.elim0, by simp [insW, V0, prodz, V84T.gexp_add hY, sub_eq_add_neg]⟩
  | succ m ih =>
    have hτ' : ∀ i, 0 ≤ (Fin.init τ : Fin m → ℝ) i ∧ (Fin.init τ : Fin m → ℝ) i ≤ β := fun i => hτ i.castSucc
    have km : ∀ i j : Fin m, key (Fin.init τ : Fin m → ℝ) i < key (Fin.init τ) j → key τ i.castSucc < key τ j.castSucc := fun i j h => by
      rw [key_lt] at h ⊢; exact h
    have mp : ∀ l : List (Fin m), (l.map Fin.castSucc).map (fun i => (A i, τ i)) = l.map fun i => ((Fin.init A : Fin m → Matrix n n ℂ) i, (Fin.init τ : Fin m → ℝ) i) :=
      fun l => by rw [List.map_map]; rfl
    show ∃ l : List (Fin (m+1)), _ ∧ _ ∧ insK _ _ _ t s = _
    by_cases hw : s ≤ τ (Fin.last m) ∧ τ (Fin.last m) < t
    · obtain ⟨l1, p1, m1, e1⟩ := ih (Fin.init A) (Fin.init τ) hτ' t (τ (Fin.last m)) hw.2.le
      obtain ⟨l2, p2, m2, e2⟩ := ih (Fin.init A) (Fin.init τ) hτ' (τ (Fin.last m)) s hw.1
      refine ⟨l1.map Fin.castSucc ++ (Fin.last m :: l2.map Fin.castSucc), ?_, ?_, ?_⟩
      · rw [List.pairwise_append, List.pairwise_cons]
        refine ⟨List.pairwise_map.2 (p1.imp fun {a b} h => km a b h), ⟨?_, List.pairwise_map.2 (p2.imp fun {a b} h => km a b h)⟩, ?_⟩
        · intro j hj
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
          exact key_lt.2 (Or.inl ((m2 i).1 hi).2)
        · intro a ha c hc
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
          have h1 : τ (Fin.last m) ≤ τ i.castSucc := ((m1 i).1 hi).1
          rcases List.mem_cons.1 hc with rfl | hc
          · rcases h1.lt_or_eq with h | h
            · exact key_lt.2 (Or.inl h)
            · exact key_lt.2 (Or.inr ⟨h.symm, Fin.castSucc_lt_last i⟩)
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
            exact key_lt.2 (Or.inl (lt_of_lt_of_le ((m2 j).1 hj).2 h1))
      · intro i
        rw [List.mem_append, List.mem_cons]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hw]
        · have a1 : j.castSucc ∈ l1.map Fin.castSucc ↔ τ (Fin.last m) ≤ τ j.castSucc ∧ τ j.castSucc < t := by
            rw [List.mem_map_of_injective (Fin.castSucc_injective m)]; exact m1 j
          have a2 : j.castSucc ∈ l2.map Fin.castSucc ↔ s ≤ τ j.castSucc ∧ τ j.castSucc < τ (Fin.last m) := by
            rw [List.mem_map_of_injective (Fin.castSucc_injective m)]; exact m2 j
          rw [a1, a2]
          have : j.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
          constructor
          · rintro (h | h | h)
            · exact ⟨hw.1.trans h.1, h.2⟩
            · exact absurd h this
            · exact ⟨h.1, h.2.trans hw.2⟩
          · intro h
            rcases le_or_gt (τ (Fin.last m)) (τ j.castSucc) with h' | h'
            · exact Or.inl ⟨h', h.2⟩
            · exact Or.inr (Or.inr ⟨h.1, h'⟩)
      · rw [insK, if_pos hw, e1, e2, List.map_append, List.map_cons, prodz_app, mp, mp, cl_id (hτ _).1 (hτ _).2]
        have : ∀ (x : Matrix n n ℂ × ℝ) l, prodz Y (x :: l) = hz Y x.1 x.2 * prodz Y l := fun x l => by simp [prodz]
        rw [this, hz]
        simp only [Matrix.mul_assoc]
    · obtain ⟨l1, p1, m1, e1⟩ := ih (Fin.init A) (Fin.init τ) hτ' t s hst
      refine ⟨l1.map Fin.castSucc, List.pairwise_map.2 (p1.imp fun {a b} h => km a b h), fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · refine ⟨fun h => ?_, fun h => absurd h hw⟩
          obtain ⟨j, -, h⟩ := List.mem_map.1 h
          exact absurd h (Fin.castSucc_lt_last j).ne
        · rw [List.mem_map_of_injective (Fin.castSucc_injective m)]; exact m1 j
      · rw [insK, if_neg hw, e1, mp]

/-- **the ordered trace is the trace of the kernel with all insertions** -/
theorem lord_ins (hY : Herm Y) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (A : Fin m → Matrix n n ℂ) (τ : Fin m → ℝ) (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ β) :
    lord β Y A τ = (insW (V0 β Y) m A τ (β+1) 0).trace := by
  obtain ⟨l, p, me, e⟩ := ins_list hY m A τ hτ (β+1) 0 (by linarith)
  have c1 : cl β (β+1) = β := by unfold cl; rw [min_eq_right (by linarith), max_eq_right hβ]
  have c2 : cl β 0 = 0 := cl_id le_rfl hβ
  have el : l = List.ofFn (srt τ) := by
    haveI : IsAntisymm (Fin m) fun i j => key τ i < key τ j := ⟨fun a b h1 h2 => absurd (h1.trans h2) (lt_irrefl _)⟩
    refine List.eq_of_perm_of_sorted (r := fun i j => key τ i < key τ j) ?_ p (sorted_list τ)
    refine (List.perm_ext_iff_of_nodup (p.imp fun {a b} h => fun hab => absurd h (by rw [hab]; exact lt_irrefl _)) (List.nodup_ofFn.2 (srt τ).injective)).2 fun i => ?_
    rw [me, List.mem_ofFn]
    exact ⟨fun _ => (srt τ).surjective i, fun _ => ⟨(hτ i).1, by linarith [(hτ i).2]⟩⟩
  rw [e, c1, c2, neg_zero, V84T.gexp_zero hY, Matrix.mul_one, el, lord_list]

/-! ## from the cube to ordered times -/
theorem cube_simp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {β : ℝ} {f : (Fin N → ℝ) → E}
    (hf : IntegrableOn f (Set.univ.pi fun _ => Set.Ioc 0 β)) (sy : ∀ (σ : Equiv.Perm (Fin N)) (r : Fin N → ℝ), Function.Injective r → (∀ j, r j ∈ Set.Ioo 0 β) → f (r ∘ σ) = f r) :
    ∫ r in Set.univ.pi fun _ => Set.Ioc 0 β, f r = (N.factorial : ℝ) • ∫ u in Simp N β, f u := by
  let e : Equiv.Perm (Fin N) → (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) := fun σ => MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
  have he : ∀ σ r, e σ r = r ∘ σ.symm := by
    intro σ r; ext i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N => ℝ) σ r (σ.symm i)
    simpa [e] using this
  have mp : ∀ σ, MeasurePreserving (e σ) := fun σ => volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ
  let S : Equiv.Perm (Fin N) → Set (Fin N → ℝ) := fun σ => e σ ⁻¹' Simp N β
  have inj : ∀ σ r, r ∈ S σ → Function.Injective r := fun σ r h => by
    have h : StrictMono (e σ r) := h.2
    rw [he] at h
    have h2 := h.injective.comp σ.injective
    have e1 : (r ∘ σ.symm) ∘ σ = r := by ext i; simp
    rwa [e1] at h2
  have io : ∀ σ r, r ∈ S σ → ∀ j, 0 < r j ∧ r j < β := fun σ r h j => by
    have h := h.1 (σ j)
    rw [he] at h; simpa using h
  have hdis : Pairwise (Function.onFun Disjoint S) := by
    intro σ σ' hne
    rw [Function.onFun, Set.disjoint_left]
    intro ts h1 h2
    have hi := inj σ ts h1
    have h1 : StrictMono (e σ ts) := h1.2
    have h2 : StrictMono (e σ' ts) := h2.2
    rw [he] at h1 h2
    have hr : Set.range (ts ∘ σ.symm) = Set.range (ts ∘ σ'.symm) := by
      rw [σ.symm.surjective.range_comp, σ'.symm.surjective.range_comp]
    have heq : ts ∘ σ.symm = ts ∘ σ'.symm := (h1.range_inj h2).1 hr
    apply hne
    have : σ.symm = σ'.symm := Equiv.ext fun i => hi (congrFun heq i)
    exact Equiv.symm_bijective.injective this
  have un : (Set.univ.pi fun _ : Fin N => Set.Ioc 0 β) =ᵐ[volume] ⋃ σ, S σ := by
    have t1 : ∀ᵐ r : Fin N → ℝ, ∀ a b : Fin N, a ≠ b → r a ≠ r b := by
      rw [ae_all_iff]; intro a; rw [ae_all_iff]; intro b; rw [ae_all_iff]; exact fun h => tie_null h
    have t2 : ∀ᵐ r : Fin N → ℝ, ∀ a : Fin N, r a ≠ β := by
      rw [ae_all_iff]; intro a
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (volume : Measure ℝ)) a).ae (p := fun x => x ≠ β) (by rw [ae_iff]; simp)
    filter_upwards [t1, t2] with r h1 h2
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have hi : Function.Injective r := fun a b h => by by_contra hn; exact h1 a b hn h
      refine Set.mem_iUnion.2 ⟨(Tuple.sort r).symm, ⟨fun i => ?_, ?_⟩⟩
      · rw [he]
        have := h (Tuple.sort r i) (Set.mem_univ _)
        exact ⟨this.1, lt_of_le_of_ne this.2 (h2 _)⟩
      · rw [he]
        exact (Tuple.monotone_sort r).strictMono_of_injective (hi.comp (Tuple.sort r).injective)
    · obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 h
      exact fun j _ => ⟨(io σ r hσ j).1, (io σ r hσ j).2.le⟩
  rw [setIntegral_congr_set un, integral_iUnion (fun σ => (e σ).measurable (simp_meas N β)) hdis (hf.congr_set_ae un.symm), tsum_fintype]
  have one : ∀ σ, ∫ r in S σ, f r = ∫ u in Simp N β, f u := fun σ => by
    have h1 : ∫ r in S σ, f r = ∫ r in S σ, f (e σ r) := by
      refine setIntegral_congr_fun ((e σ).measurable (simp_meas N β)) fun r hr => ?_
      show f r = f (e σ r)
      rw [he, sy σ.symm r (inj σ r hr) fun j => io σ r hr j]
    rw [h1]
    exact (mp σ).setIntegral_preimage_emb (e σ).measurableEmbedding f (Simp N β)
  rw [Finset.sum_congr rfl fun σ _ => one σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm
#print axioms ins_chain
#print axioms lord_ins
#print axioms cube_simp
end FH.W15
