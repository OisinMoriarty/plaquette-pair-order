/-
FH.R5_PM: **the new clauses of `Mod5` for the definite path model `pmB`** (and the geometry for `FH.PA.pm`).
PROVED: `gxB`, `gx_pm` (balls about cells, `col`), `amonoB`, `areflB`, `wilocB` (the density of a cube reads the cells of the cube). NAMED (`RestB`): locality of the integrals against the interior kernel, and the joint measurability in the marks with finite kernels.
`Mod5B`: `Mod2` for `pmB` and `RestB` give `Mod5`. No axioms, no `sorry`.
-/
import FH.PB_Geo
import FH.PB_F0
import FH.R5_C10
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.R5
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma col_dP {a : ℝ × ℝ × ℝ} {ρ D : ℝ} {z z' : RC d J} (h : z ∈ Bl (d := d) (J := J) a ρ) (h' : dP d J (pos z) (pos z') ≤ D) : z' ∈ Bl (d := d) (J := J) a (ρ + D) := by
  have h1 : dP d J (pos z) a ≤ ρ + 1 / 2 := (Finset.mem_filter.1 h).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have := dP_tri (d := d) (J := J) (pos z') (pos z) a
  rw [dP_symm (pos z') (pos z)] at this; linarith
/-- **geometry of the cells of `pmB`** -/
theorem gxB (P : Params) (hor : Bool) {Cv : ℝ} (hC : 108 ≤ Cv) : Gx (pmB d P hor J) Cv where
  cell_card z ρ h := by
    classical
    refine le_trans (le_of_eq ?_) (pmB_ball_cell d P hor J hC z h)
    congr 2
  col a ρ D z z' _ _ h h' := col_dP h h'
/-- the same for the first path model `FH.PA.pm` -/
theorem gx_pm (P : Params) (hor : Bool) {Cv : ℝ} (hC : 108 ≤ Cv) : Gx (pm P hor d J) Cv where
  cell_card z ρ h := by
    classical
    refine le_trans (le_of_eq ?_) (pm_ball_cell d P hor J hC z h)
    congr 2
  col a ρ D z z' _ _ h h' := col_dP h h'
theorem amonoB (X X' : Finset (RC d J)) (ω ω' : HB d J) (h : X ⊆ X') (H : agB X' ω ω') : agB X ω ω' :=
  ⟨fun x t h0 h1 hc => H.1 x t h0 h1 (h hc), fun x hc => H.2 x (h hc)⟩
theorem areflB (X : Finset (RC d J)) (ω : HB d J) : agB X ω ω := ⟨fun _ _ _ _ _ => ⟨rfl, fun _ _ => Iff.rfl⟩, fun _ _ => rfl⟩

/-! ## the density of a cube reads the cells of the cube -/
lemma tj_real {j : ℤ} (h0 : 0 ≤ j) (h1 : j < J) : (((tj J j : Fin J) : ℕ) : ℝ) = j := by
  have h : ((tj J j : Fin J) : ℕ) = (j % J).toNat := rfl
  rw [h, Int.emod_eq_of_lt h0 h1]
  have := Int.toNat_of_nonneg h0
  exact_mod_cast this
/-- an interior point lies in a cell of the cube -/
lemma cell_in {Q : Box} {x : Pl d} {t : ℝ} (h0 : 0 < t) (h1 : t < J) (hx : inS Q x) (ht : inT Q J t) : cellR (x, t) ∈ cls' (d := d) (J := J) Q := by
  obtain ⟨p1, p2, p3⟩ : (pos (cellR (x, t) : RC d J)).1 = ((x.1 : ℕ) : ℝ) ∧ (pos (cellR (x, t) : RC d J)).2.1 = ((x.2 : ℕ) : ℝ) ∧ |(pos (cellR (x, t) : RC d J)).2.2 - t| ≤ 1 / 2 := by
    have f0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 h0.le
    have f1 : ⌊t⌋ < J := by have := (Int.floor_le t).trans_lt h1; exact_mod_cast this
    have fl := Int.floor_le t; have fu := Int.lt_floor_add_one t
    unfold cellR
    split_ifs with h
    · have h' : t = ⌊t⌋ := by have := Int.self_sub_floor t; simp only at h; rw [h] at this; linarith
      have g0 : 0 < ⌊t⌋ := by rw [h'] at h0; exact_mod_cast h0
      refine ⟨by simp [pos], by simp [pos], ?_⟩
      simp only [pos, reduceCtorEq, if_true]
      rw [tj_real (by omega) (by omega)]; push_cast
      rw [show (⌊t⌋ : ℝ) - 1 + 1 / 2 + 1 / 2 - t = 0 by linarith]; norm_num
    · refine ⟨by simp [pos], by simp [pos], ?_⟩
      simp only [pos, reduceCtorEq, if_false, add_zero]
      rw [tj_real f0 f1, abs_le]; constructor <;> linarith
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  simp only [rlc, p1, p2]
  refine ⟨by linarith [hx.1], by linarith [hx.2], ?_⟩
  have := cdf_tri (p := J) dpos (t - (Q.t0 + Q.len / 2)) ((pos (cellR (x, t) : RC d J)).2.2 - t)
  rw [show t - (Q.t0 + Q.len / 2) + ((pos (cellR (x, t) : RC d J)).2.2 - t) = (pos (cellR (x, t) : RC d J)).2.2 - (Q.t0 + Q.len / 2) by ring] at this
  have h2 := (cdf_le (p := J) dpos ((pos (cellR (x, t) : RC d J)).2.2 - t)).trans p3
  have h3 : |cdf J (t - (Q.t0 + Q.len / 2))| < Q.len / 2 := ht
  linarith
lemma acs_inj (ω : HB d J) : Function.Injective fun i => (ω.1.2 i, ω.1.1.2.2 i) := fun i j h =>
  ω.2.ord.injective (by show key _ = key _; exact congrArg key h)
lemma mem_acs {ω : HB d J} {a : ℝ × Ac d} : a ∈ acs ω.1 ↔ ∃ i, (ω.1.2 i, ω.1.1.2.2 i) = a := by unfold acs; rw [List.mem_ofFn]
/-- **`w^i_{Q,y}` reads `X ⊇ Q`** -/
theorem wilocB (P : Params) (hor : Bool) (Q : (pmB d P hor J).Cb) (X : Finset (pmB d P hor J).Cell) (y : C.Fld) (ω ω' : (pmB d P hor J).Hist) (hQ : (pmB d P hor J).cells Q ⊆ X) (H : agB X ω ω') :
    (pmB d P hor J).wi Q y ω = (pmB d P hor J).wi Q y ω' := by
  classical
  show wiT Q.1 P hor J y ω.1 = wiT Q.1 P hor J y ω'.1
  have hQ' : cls' (d := d) (J := J) Q.1 ⊆ X := hQ
  let f : ℝ × Ac d → ℂ := fun a => if inA Q.1 J a then ta hor y a.2 else 1
  have pr : ∀ ω : HB d J, (∏ i, if inA Q.1 J (ω.1.2 i, ω.1.1.2.2 i) then ta hor y (ω.1.1.2.2 i) else 1) = ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)), f a := fun ω => by
    rw [Finset.prod_image fun i _ j _ h => acs_inj ω h]
  -- an action with a factor has a unit in the cube
  have uni : ∀ {ω : HB d J} {a}, a ∈ acs ω.1 → f a ≠ 1 → (0 < a.1 ∧ a.1 < J) ∧ ∃ u ∈ uo a.2, cellR (u.1, a.1) ∈ X := by
    intro ω a ha hf
    obtain ⟨i, hi⟩ := mem_acs.1 ha
    have tm := ω.2.tm i
    have ia : inA Q.1 J a := by by_contra h; exact hf (if_neg h)
    have e1 : a.1 = ω.1.2 i := by rw [← hi]
    rw [← e1] at tm
    refine ⟨tm, ?_⟩
    obtain ⟨t, b⟩ := a
    cases b with
    | inr p => exact absurd (show f (t, Sum.inr p) = 1 by show (if _ then ta hor y (Sum.inr p) else 1) = 1; rw [if_pos ia]; rfl) hf
    | inl e =>
      obtain ⟨u, hu⟩ : ∃ u, u ∈ uo (Sum.inl e : Ac d) := by
        unfold uo; obtain ⟨e, he⟩ := e
        cases e <;> exact ⟨_, List.mem_map_of_mem List.mem_cons_self⟩
      exact ⟨u, hu, hQ' (cell_in tm.1 tm.2 (ia.2 u hu) ia.1)⟩
  have sub : ∀ {ω ω' : HB d J}, agB X ω ω' → ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)), f a = ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)) ∪ Finset.univ.image (fun i => (ω'.1.2 i, ω'.1.1.2.2 i)), f a := fun {ω ω'} H => by
    refine Finset.prod_subset Finset.subset_union_left fun a ha hn => ?_
    by_contra hf
    have ha' : a ∈ acs ω'.1 := by
      rcases Finset.mem_union.1 ha with h | h
      · exact absurd h hn
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact mem_acs.2 ⟨i, hi⟩
    obtain ⟨tm, u, hu, hc⟩ := uni ha' hf
    have := ((H.1 u.1 a.1 tm.1 tm.2 hc).2 a.2 ⟨u, hu, rfl⟩).2 ha'
    obtain ⟨i, hi⟩ := mem_acs.1 this
    exact hn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have H' : agB X ω' ω := ⟨fun x t h0 h1 hc => ⟨(H.1 x t h0 h1 hc).1.symm, fun a ha => ((H.1 x t h0 h1 hc).2 a ha).symm⟩, fun x hc => (H.2 x hc).symm⟩
  have oc : ocR J ω.1 (fun x t => inS Q.1 x ∧ inT Q.1 J t) = ocR J ω'.1 (fun x t => inS Q.1 x ∧ inT Q.1 J t) := by
    unfold ocR
    refine Finset.sum_congr rfl fun x _ => intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ t : ℝ, t ≠ J := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with t ht hI
    rw [Set.uIoc_of_le (Nat.cast_nonneg _)] at hI
    split_ifs with h
    · rw [(H.1 x t hI.1 (lt_of_le_of_ne hI.2 ht) (hQ' (cell_in hI.1 (lt_of_le_of_ne hI.2 ht) h.1 h.2))).1]
    · rfl
  unfold wiT
  rw [pr ω, pr ω', oc, sub H, sub H', Finset.union_comm]

/-- NAMED: what is left of `Mod5` for `pmB`: (1) l. 1066: the coefficients of a residual label read the enlarged footprint; for this the integral of a function of `X ⊇ Q` against the interior kernel must depend on the exterior through `X` only;
(2) l. 1062: `N_{A,i}` is an integral over the marks `θ_A`, so everything must be jointly measurable in the mark list, for a σ-algebra `mG` -/
structure RestB (P : Params) (hor : Bool) (g : ℝ) (mG : MeasurableSpace (ML (pmB d P hor J))) : Prop where
  kloc : ∀ Q X G p q, (pmB d P hor J).cells Q ⊆ X → (∀ z ∈ G, (pmB d P hor J).mcell z ∈ X) → FH.C.Same (pmB d P hor J) agB X p q → ∀ F : (pmB d P hor J).Hist → ℂ, Measurable F → (∀ ω ω', agB X ω ω' → F ω = F ω') →
    ∫ ω, F ω ∂(pmB d P hor J).ker g Q G ((pmB d P hor J).ext Q p.1 p.2) = ∫ ω, F ω ∂(pmB d P hor J).ker g Q G ((pmB d P hor J).ext Q q.1 q.2)
  mx : Mx (pmB d P hor J) mG g
/-- **the class `Mod5` for `pmB`** -/
theorem Mod5B {P : Params} {hor : Bool} {g : ℝ} {mG : MeasurableSpace (ML (pmB d P hor J))} {c : FH.C.Cst} {C₅ R₁ : ℝ} (hC : 108 ≤ c.Cv) (h : Mod2 (pmB d P hor J) KiB KtB g agB c C₅ R₁) (r : RestB P hor g mG) :
    Mod5 (pmB d P hor J) mG KiB KtB g agB c C₅ R₁ :=
  { h with
    gx := gxB P hor hC
    lx := ⟨amonoB, areflB, fun Q X y ω ω' => wilocB P hor Q X y ω ω', r.kloc⟩
    mx := r.mx }
#print axioms gxB
#print axioms gx_pm
#print axioms wilocB
#print axioms Mod5B
end FH.R5
