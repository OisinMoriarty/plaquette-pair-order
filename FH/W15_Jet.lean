/-
FH.W15_Jet. (A1) **`V84Z.zex` is the Taylor jet of a time-ordered trace with probe strengths.**
`psi Z x y`: Dyson series about `e^{-βY}`, written over the cube with `1/n!`, latest time on the left, ties by position. An event slot
`k` contributes `y k • O r e` to the generator, a density slot `i` the factor `1 + y i • N x'` at its sampling time.
The `N` need not commute. No axioms, no `sorry`.
-/
import FH.W15_Lord
import FH.W14_Jet
set_option linter.unusedVariables false
open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
noncomputable section
namespace FH.W15
open Classical FH.V84T FH.V84Z FH.C FH.C86Z FH.W13 FH.W14
variable {n : Type} [Fintype n] [DecidableEq n] {T X E : Type} [Fintype T] [Fintype X] [Fintype E]
variable (Z : Src n T X E) (x : Fin 4 → Coord T X E)

def isE : Coord T X E → Prop | .inl _ => False | .inr _ => True
/-- density insertion of a slot -/
def Bb (i : Fin 4) : Matrix n n ℂ := match x i with | .inl (_,a) => Z.N a | .inr _ => 0
def bt (i : Fin 4) : ℝ := match x i with | .inl (t,_) => Z.s t | .inr _ => 0
/-- event insertion of a slot -/
def Ob (k : Fin 4) (r : ℝ) : Matrix n n ℂ := match x k with | .inl _ => 0 | .inr e => Z.O r e

/-- insertions: four fixed positions, then `N` integrated ones -/
def An (y : Fld) (N : ℕ) (r : Fin N → ℝ) : Fin (4+N) → Matrix n n ℂ :=
  Fin.append (fun i => 1 + y i • Bb Z x i) fun j => ∑ k, y k • Ob Z x k (r j)
def tn (N : ℕ) (r : Fin N → ℝ) : Fin (4+N) → ℝ := Fin.append (bt Z x) r
def cube (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi fun _ => volume.restrict (Set.Ioc 0 Z.β)
def term (N : ℕ) (y : Fld) : ℂ := (N.factorial : ℂ)⁻¹ * ∫ r, lord Z.β Z.Y (An Z x y N r) (tn Z x N r) ∂cube Z N
/-- **the ordered trace with probe strengths** -/
def psi (y : Fld) : ℂ := ∑' N, term Z x N y

instance (N : ℕ) : IsFiniteMeasure (cube Z N) := by unfold cube; infer_instance

/-! ## expansion of one order -/
/-- the insertion of choice `a` at a position -/
def Bq (N : ℕ) (r : Fin N → ℝ) : Fin (4+N) → Option (Fin 4) → Matrix n n ℂ :=
  Fin.append (fun i a => match a with | none => 1 | some k => if k = i then Bb Z x i else 0)
    fun j a => match a with | none => 0 | some k => Ob Z x k (r j)
def G (N : ℕ) (q : Fin (4+N) → Option (Fin 4)) (r : Fin N → ℝ) : ℂ := lord Z.β Z.Y (fun p => Bq Z x N r p (q p)) (tn Z x N r)

variable {Z x}
theorem An_sum (y : Fld) (N : ℕ) (r : Fin N → ℝ) : An Z x y N r = fun p => ∑ a, co y a • Bq Z x N r p a := by
  funext p
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · simp only [An, Bq, Fin.append_left, Fintype.sum_option, co, one_smul]
    congr 1
    rw [Finset.sum_eq_single i (fun k _ h => by simp [h]) (by simp)]; simp
  · simp only [An, Bq, Fin.append_right, Fintype.sum_option, co, smul_zero, zero_add]

theorem lord_q (y : Fld) (N : ℕ) (r : Fin N → ℝ) :
    lord Z.β Z.Y (An Z x y N r) (tn Z x N r) = ∑ q : Fin (4+N) → Option (Fin 4), (∏ p, co y (q p)) * G Z x N q r := by
  rw [An_sum]; exact lord_expand Z.β (fun _ a => co y a) (Bq Z x N r) (tn Z x N r)

theorem cube_ae {N : ℕ} : ∀ᵐ r ∂cube Z N, ∀ j, r j ∈ Set.Ioc 0 Z.β := by
  unfold cube; rw [ae_all_iff]
  exact fun j => (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => volume.restrict (Set.Ioc 0 Z.β)) j).ae (ae_restrict_mem measurableSet_Ioc)

theorem bt_ok (hZ : Z.Ok) (i : Fin 4) : |bt Z x i| ≤ Z.β := by
  unfold bt
  rcases x i with ⟨t,a⟩ | e
  · change |Z.s t| ≤ Z.β; rw [abs_of_nonneg (hZ.samp t).1]; exact (hZ.samp t).2
  · simpa using hZ.pos.le

theorem tn_ok (hZ : Z.Ok) {N : ℕ} {r : Fin N → ℝ} (h : ∀ j, r j ∈ Set.Ioc 0 Z.β) (p) : |tn Z x N r p| ≤ Z.β := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · simpa only [tn, Fin.append_left] using bt_ok hZ i
  · simp only [tn, Fin.append_right]; rw [abs_of_pos (h j).1]; exact (h j).2

theorem Ob_ok (hZ : Z.Ok) (k : Fin 4) (a b : n) : Measurable (fun r => Ob Z x k r a b) ∧ ∃ C : ℝ, ∀ r, ‖Ob Z x k r a b‖ ≤ C := by
  unfold Ob
  rcases x k with ⟨t,c⟩ | e
  · exact ⟨measurable_const, 0, fun r => by simp⟩
  · exact hZ.slope e a b

theorem G_int (hZ : Z.Ok) (N : ℕ) (q) : Integrable (G Z x N q) (cube Z N) := by
  refine lord_integrable hZ.herm (A := fun p r => Bq Z x N r p (q p)) (t := fun p r => tn Z x N r p) (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) p
    · simp only [Bq, Fin.append_left]; exact MB.const _
    · simp only [Bq, Fin.append_right]
      rcases q (Fin.natAdd 4 j) with _ | k
      · exact MB.const _
      · intro a b
        obtain ⟨hm, C, hC⟩ := Ob_ok (x := x) hZ k a b
        exact ⟨hm.comp (measurable_pi_apply j), C, ae_of_all _ fun r => hC _⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) p
    · simp only [tn, Fin.append_left]; exact measurable_const
    · simp only [tn, Fin.append_right]; exact measurable_pi_apply j
  · filter_upwards [cube_ae (Z := Z)] with r hr
    exact tn_ok hZ hr p

theorem term_q (hZ : Z.Ok) (N : ℕ) (y : Fld) :
    term Z x N y = (N.factorial : ℂ)⁻¹ * ∑ q : Fin (4+N) → Option (Fin 4), (∏ p, co y (q p)) * ∫ r, G Z x N q r ∂cube Z N := by
  unfold term
  simp only [lord_q]
  rw [integral_finset_sum _ fun q _ => (G_int hZ N q).const_mul _]
  simp only [integral_const_mul]

theorem co_hol (r : ℝ) (a : Option (Fin 4)) : Hol r fun y => co y a := by
  rcases a with _ | k
  · exact hol_const 1
  · exact (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) k).differentiableOn

theorem mono_hol (r : ℝ) {ι : Type*} (S : Finset ι) (q : ι → Option (Fin 4)) : Hol r fun y => ∏ p ∈ S, co y (q p) := by
  induction S using Finset.induction_on with
  | empty => simpa using hol_const 1
  | insert a S ha ih => simp only [Finset.prod_insert ha]; exact (co_hol r _).mul ih

/-- every slot of `s`, and no other, is used exactly once -/
def Good (s : Finset (Fin 4)) {N : ℕ} (q : Fin (4+N) → Option (Fin 4)) : Prop :=
  ∀ k, (Finset.univ.filter fun p => q p = some k).card = if k ∈ s then 1 else 0

theorem term_hol (hZ : Z.Ok) (N : ℕ) (r : ℝ) : Hol r (term Z x N) := by
  rw [show term Z x N = _ from funext (term_q hZ N)]
  exact (hol_const _).mul (Hol.sum _ fun q _ => (mono_hol r _ q).mul (hol_const _))

theorem D_smul {r : ℝ} (h0 : 0 < r) {φ : Fld → ℂ} (h : Hol r φ) (a : ℂ) (s) : D s (fun y => a * φ y) 0 = a * D s φ 0 := by
  have h2 := ((Tj.of (x := fun _ : Fin 4 => (0 : Fin 1)) h).smul h0 a).cf s
  rw [h2, Jet.base_mul, ← (Tj.of (x := fun _ : Fin 4 => (0 : Fin 1)) h).cf s]

theorem D_term (hZ : Z.Ok) (N : ℕ) (s : Finset (Fin 4)) :
    D s (term Z x N) 0 = (N.factorial : ℂ)⁻¹ * ∑ q : Fin (4+N) → Option (Fin 4), if Good s q then ∫ r, G Z x N q r ∂cube Z N else 0 := by
  have m0 : (0 : Fld) ∈ Bl 1 := Metric.mem_ball_self one_pos
  have hq : ∀ q : Fin (4+N) → Option (Fin 4), Hol 1 fun y => (∏ p, co y (q p)) * ∫ r, G Z x N q r ∂cube Z N := fun q => (mono_hol 1 _ q).mul (hol_const _)
  rw [show term Z x N = _ from funext (term_q hZ N), D_smul one_pos (Hol.sum _ fun q _ => hq q), D_sum _ (fun q _ => hq q) s m0]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show (fun y : Fld => (∏ p, co y (q p)) * ∫ r, G Z x N q r ∂cube Z N) = fun y => (∫ r, G Z x N q r ∂cube Z N) * ∏ p, co y (q p) from
    funext fun y => mul_comm _ _, D_smul one_pos (mono_hol 1 _ q), D_mono]
  unfold Good
  split_ifs <;> simp

/-! ## the good choices are the bijections to the event slots -/
variable (x) in
/-- event slots in `s` -/
def Ev (s : Finset (Fin 4)) : Finset (Fin 4) := s.filter fun k => isE (x k)
variable (x) in
def qo (s : Finset (Fin 4)) {N : ℕ} (e : Fin N ≃ Ev x s) : Fin (4+N) → Option (Fin 4) :=
  Fin.append (fun i => if i ∈ s ∧ ¬ isE (x i) then some i else none) fun j => some (e j : Fin 4)

theorem qo_inj (s : Finset (Fin 4)) {N : ℕ} : Function.Injective (qo x s (N := N)) := fun e e' h => by
  ext j
  have := congrFun h (Fin.natAdd 4 j)
  simp only [qo, Fin.append_right, Option.some.injEq] at this
  rw [this]

theorem qo_good (s : Finset (Fin 4)) {N : ℕ} (e : Fin N ≃ Ev x s) : Good s (qo x s e) := fun k => by
  by_cases hs : k ∈ s
  · rw [if_pos hs, Finset.card_eq_one]
    by_cases he : isE (x k)
    · have hk : k ∈ Ev x s := Finset.mem_filter.2 ⟨hs, he⟩
      refine ⟨Fin.natAdd 4 (e.symm ⟨k,hk⟩), ?_⟩
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p
      · simp only [qo, Fin.append_left]
        constructor
        · intro h
          split_ifs at h with h1
          obtain rfl := Option.some.inj h; exact absurd he h1.2
        · intro h; have := congrArg Fin.val h; simp at this; omega
      · simp only [qo, Fin.append_right, Option.some.injEq]
        constructor
        · intro h; congr 1; rw [Equiv.eq_symm_apply]; exact Subtype.ext h
        · intro h
          have : j = e.symm ⟨k,hk⟩ := by
            have := congrArg Fin.val h; simp only [Fin.coe_natAdd] at this; exact Fin.ext (by omega)
          rw [this, Equiv.apply_symm_apply]
    · refine ⟨Fin.castAdd N k, ?_⟩
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p
      · simp only [qo, Fin.append_left]
        constructor
        · intro h
          split_ifs at h with h1
          rw [Option.some.inj h]
        · intro h
          have : i = k := Fin.ext (by simpa using congrArg Fin.val h)
          subst this; rw [if_pos ⟨hs,he⟩]
      · simp only [qo, Fin.append_right, Option.some.injEq]
        constructor
        · intro h; exact absurd (h ▸ (Finset.mem_filter.1 (e j).2).2) he
        · intro h; have := congrArg Fin.val h; simp at this; omega
  · rw [if_neg hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) p
    · simp only [qo, Fin.append_left]
      intro h
      split_ifs at h with h1
      obtain rfl := Option.some.inj h; exact hs h1.1
    · simp only [qo, Fin.append_right, Option.some.injEq]
      intro h; exact hs (h ▸ (Finset.mem_filter.1 (e j).2).1)

theorem G_vanish {N : ℕ} {q : Fin (4+N) → Option (Fin 4)} (r : Fin N → ℝ) {p} (h : Bq Z x N r p (q p) = 0) : G Z x N q r = 0 :=
  lord_zero Z.β _ (i := p) h

theorem good_ex {s : Finset (Fin 4)} {N : ℕ} {q : Fin (4+N) → Option (Fin 4)} (h : Good s q) (hn : ∃ r, G Z x N q r ≠ 0) :
    ∃ e, qo x s e = q := by
  obtain ⟨r, hr⟩ := hn
  have nz : ∀ p, Bq Z x N r p (q p) ≠ 0 := fun p hp => hr (G_vanish r hp)
  have mem : ∀ p k, q p = some k → k ∈ s := fun p k hp => by
    by_contra hs
    have := h k
    rw [if_neg hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this (Finset.mem_univ p) hp
  have uni : ∀ p p' k, q p = some k → q p' = some k → p = p' := fun p p' k hp hp' => by
    have := h k
    rw [if_pos (mem p k hp)] at this
    exact Finset.card_le_one.1 this.le p (by simp [hp]) p' (by simp [hp'])
  have ex : ∀ k ∈ s, ∃ p, q p = some k := fun k hk => by
    have := h k
    rw [if_pos hk] at this
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (this ▸ one_pos)
    exact ⟨p, by simpa using hp⟩
  have base : ∀ i, q (Fin.castAdd N i) = none ∨ (q (Fin.castAdd N i) = some i ∧ ¬ isE (x i)) := fun i => by
    have := nz (Fin.castAdd N i)
    simp only [Bq, Fin.append_left] at this
    cases hq : q (Fin.castAdd N i) with
    | none => exact Or.inl rfl
    | some k =>
      rw [hq] at this
      by_cases hk : k = i
      · subst hk
        refine Or.inr ⟨rfl, fun he => this ?_⟩
        simp only [if_true, Bb]
        cases hx : x k with
        | inl a => rw [hx] at he; exact he.elim
        | inr e => rfl
      · simp [hk] at this
  have evt : ∀ j, ∃ k, q (Fin.natAdd 4 j) = some k ∧ isE (x k) := fun j => by
    have := nz (Fin.natAdd 4 j)
    simp only [Bq, Fin.append_right] at this
    cases hq : q (Fin.natAdd 4 j) with
    | none => rw [hq] at this; simp at this
    | some k =>
      rw [hq] at this
      refine ⟨k, rfl, ?_⟩
      simp only [Ob] at this
      cases hx : x k with
      | inl a => rw [hx] at this; simp at this
      | inr e => trivial
  choose g hg he using evt
  let F : Fin N → Ev x s := fun j => ⟨g j, Finset.mem_filter.2 ⟨mem _ _ (hg j), he j⟩⟩
  have bij : Function.Bijective F := by
    refine ⟨fun j j' hj => ?_, fun ⟨k, hk⟩ => ?_⟩
    · have e1 : g j = g j' := congrArg Subtype.val hj
      have := congrArg Fin.val (uni _ _ (g j) (hg j) (e1 ▸ hg j'))
      simp only [Fin.coe_natAdd] at this; exact Fin.ext (by omega)
    · obtain ⟨p, hp⟩ := ex k (Finset.mem_filter.1 hk).1
      revert hp
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p
      · intro hp
        rcases base i with h1 | ⟨h1, h2⟩
        · rw [h1] at hp; exact absurd hp (by simp)
        · rw [h1] at hp; obtain rfl := Option.some.inj hp; exact absurd (Finset.mem_filter.1 hk).2 h2
      · intro hp
        exact ⟨j, Subtype.ext (Option.some.inj ((hg j).symm.trans hp))⟩
  refine ⟨Equiv.ofBijective F bij, funext fun p => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · simp only [qo, Fin.append_left]
    rcases base i with h1 | ⟨h1, h2⟩
    · rw [h1, if_neg]
      rintro ⟨hs, hi⟩
      obtain ⟨p, hp⟩ := ex i hs
      revert hp
      refine Fin.addCases (fun i' => ?_) (fun j => ?_) p
      · intro hp
        rcases base i' with h3 | ⟨h3, h4⟩
        · rw [h3] at hp; exact absurd hp (by simp)
        · rw [h3] at hp; obtain rfl := Option.some.inj hp; rw [h1] at h3; exact absurd h3 (by simp)
      · intro hp
        exact hi (Option.some.inj ((hg j).symm.trans hp) ▸ he j)
    · rw [h1, if_pos ⟨mem _ _ h1, h2⟩]
  · simp only [qo, Fin.append_right]
    exact (hg j).symm

#print axioms D_term
#print axioms qo_good
#print axioms good_ex
end FH.W15
