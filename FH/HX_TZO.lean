/-
FH.HX_TZO: ground energies of the shapes of Lemma G.1: reindexing the bonds, removing the wrap bonds, tiling (`E_pair`).
-/
import FH.HX_TZN

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX FH.P

section re
variable {D : Local} {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) {I J : Type} [Fintype I] [Fintype J] (ψ : I ≃ J) (fs sn : J → S) (ε μ u γ : ℝ)
/-- renaming the bonds changes nothing -/
lemma gE_bd : gE D o (fs ∘ ψ) (sn ∘ ψ) ε μ u γ = gE D o fs sn ε μ u γ := by
  have s1 : gS1 D o (fs ∘ ψ) (sn ∘ ψ) z0 = gS1 D o fs sn z0 := by unfold gS1; exact ψ.sum_comp fun e => gS1e D o fs sn z0 e
  have s2 : gS2 D o (fs ∘ ψ) (sn ∘ ψ) z0 = gS2 D o fs sn z0 := by
    rw [gS2_s2, gS2_s2, ← ψ.sum_comp]; exact Finset.sum_congr rfl fun e _ => ψ.sum_comp fun e' => s2G D o fs sn (ψ e) e'
  have h : gHel D o (fs ∘ ψ) (sn ∘ ψ) z0 ε = gHel D o fs sn z0 ε := by unfold gHel; congr 2; exact ψ.sum_comp fun e => gW D o fs sn z0 e
  have p : (gPhi D (fs ∘ ψ) (sn ∘ ψ) : Matrix (S → Loc) (S → Loc) ℂ) = gPhi D fs sn := by unfold gPhi; exact ψ.sum_comp fun e => (D.v0 : ℂ) • 1 + (D.f : ℂ) • (qq (fs e) + qq (sn e))
  unfold gE gK gH gU gV; rw [s1, s2, h, p]
lemma gE_re (hD : D.Good) {S' : Type} [Fintype S'] [DecidableEq S'] {o' : S' → ℕ} (ho : Function.Injective o) (ho' : Function.Injective o') (c : S ≃ S')
    {f g : I → S} {f' g' : J → S'} (hf : ∀ i, f' (ψ i) = c (f i)) (hg : ∀ i, g' (ψ i) = c (g i)) : gE D o f g ε μ u γ = gE D o' f' g' ε μ u γ := by
  rw [gE_iso hD ho ho' c, ← gE_bd o' ψ f' g']; congr 1 <;> funext i
  · exact (hf i).symm
  · exact (hg i).symm
end re

/-! ## bonds of a shape -/
lemma nb_t {s : FHG.Shape} {x y : s.V} (h : s.nb x true = some y) : y.2 = x.2 ∧ (x.1.1 + 1 < s.a ∧ y.1.1 = x.1.1 + 1 ∨ ¬ x.1.1 + 1 < s.a ∧ s.per = true ∧ y.1.1 = 0) := by
  unfold FHG.Shape.nb at h; rw [if_pos rfl] at h; split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h; exact ⟨rfl, Or.inl ⟨h1, rfl⟩⟩
  · obtain rfl := Option.some.inj h; exact ⟨rfl, Or.inr ⟨h1, h2, rfl⟩⟩
lemma nb_f {s : FHG.Shape} {x y : s.V} (h : s.nb x false = some y) : y.1 = x.1 ∧ (x.2.1 + 1 < s.b ∧ y.2.1 = x.2.1 + 1 ∨ ¬ x.2.1 + 1 < s.b ∧ s.per = true ∧ y.2.1 = 0) := by
  unfold FHG.Shape.nb at h; rw [if_neg Bool.false_ne_true] at h; split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h; exact ⟨rfl, Or.inl ⟨h1, rfl⟩⟩
  · obtain rfl := Option.some.inj h; exact ⟨rfl, Or.inr ⟨h1, h2, rfl⟩⟩
lemma nb_inj {s : FHG.Shape} {x x' y : s.V} {j : Bool} (h : s.nb x j = some y) (h' : s.nb x' j = some y) : x = x' := by
  cases j
  · obtain ⟨a, b⟩ := nb_f h; obtain ⟨a', b'⟩ := nb_f h'
    refine Prod.ext (a.symm.trans a') (Fin.ext ?_); have := x.2.2; have := x'.2.2; omega
  · obtain ⟨a, b⟩ := nb_t h; obtain ⟨a', b'⟩ := nb_t h'
    refine Prod.ext (Fin.ext ?_) (a.symm.trans a'); have := x.1.2; have := x'.1.2; omega
lemma bsn_nb {s : FHG.Shape} (e : Bd s) : s.nb e.1.1 e.1.2 = some (bsn e) := (Option.some_get e.2).symm
lemma Bd_ext {s : FHG.Shape} {e e' : Bd s} (h : e.1.1 = e'.1.1) (h' : e.1.2 = e'.1.2) : e = e' := Subtype.ext (Prod.ext h h')
/-- every shape of Lemma G.1 has degree at most 4 and no loops -/
lemma gr_ok {s : FHG.Shape} (h : s.Ok) : Gr4 (bfs (s := s)) bsn where
  deg x := by
    have : (Finset.univ.filter fun e : Bd s => x ∈ gs2 bfs bsn e).card ≤ (Finset.univ : Finset (Bool × Bool)).card := by
      refine Finset.card_le_card_of_injOn (fun e => (e.1.2, decide (e.1.1 = x))) (fun _ _ => Finset.mem_univ _) ?_
      intro e he e' he' hc
      rw [Finset.mem_coe, Finset.mem_filter] at he he'
      have he := he.2; have he' := he'.2; unfold gs2 at he he'; rw [Finset.mem_insert, Finset.mem_singleton] at he he'
      obtain ⟨c1, c2⟩ := Prod.mk.inj hc
      have c2 : (e.1.1 = x) ↔ (e'.1.1 = x) := by simpa using c2
      by_cases k : e.1.1 = x
      · exact Bd_ext (k.trans (c2.mp k).symm) c1
      · have k' : ¬ e'.1.1 = x := fun q => k (c2.mpr q)
        have a : x = bsn e := he.resolve_left fun q => k q.symm
        have a' : x = bsn e' := he'.resolve_left fun q => k' q.symm
        have b := bsn_nb e; have b' := bsn_nb e'; rw [← a] at b; rw [← a', ← c1] at b'
        exact Bd_ext (nb_inj b b') c1
    exact this
  ne e hne := by
    have b := bsn_nb e; rw [← hne] at b; have b : s.nb e.1.1 e.1.2 = some e.1.1 := b
    unfold FHG.Shape.Ok at h
    cases hj : e.1.2
    · rw [hj] at b; obtain ⟨-, b⟩ := nb_f b
      rcases b with ⟨_, b⟩ | ⟨b1, b2, b3⟩
      · omega
      · rw [if_pos b2] at h; omega
    · rw [hj] at b; obtain ⟨-, b⟩ := nb_t b
      rcases b with ⟨_, b⟩ | ⟨b1, b2, b3⟩
      · omega
      · rw [if_pos b2] at h; omega
/-! ## energies -/
section en
variable {D : Local} (hD : D.Good) {ε μ u γ : ℝ} (hR : Rng D ε μ u γ)
/-- ground energy of a shape -/
def Esh (D : Local) (ε μ u γ : ℝ) (s : FHG.Shape) : ℝ := gE D (ord s) (bfs (s := s)) bsn ε μ u γ
lemma gE_univ {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) {I : Type} [Fintype I] (fs sn : I → S) :
    gE D o (fun e : (Finset.univ : Finset I) => fs e.1) (fun e : (Finset.univ : Finset I) => sn e.1) ε μ u γ = gE D o fs sn ε μ u γ := by
  let ψ : (Finset.univ : Finset I) ≃ I := ⟨fun e => e.1, fun e => ⟨e, Finset.mem_univ e⟩, fun _ => rfl, fun _ => rfl⟩
  have h := gE_bd (D := D) o ψ fs sn ε μ u γ
  exact h
include hD hR in
/-- comparison with a subfamily of the bonds -/
lemma edge_sub {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} (ho : Function.Injective o) {I : Type} [Fintype I] [DecidableEq I] {fs sn : I → S} (hG : Gr4 fs sn)
    {J : Type} [Fintype J] (φ : J → I) (hφ : Function.Injective φ) {n : ℕ} (hn : (Finset.univ.filter fun e => ∀ i, φ i ≠ e).card ≤ n) :
    |gE D o fs sn ε μ u γ - gE D o (fs ∘ φ) (sn ∘ φ) ε μ u γ| ≤ cE D * n := by
  set K : Finset I := Finset.univ.image φ with hK
  have t := edge_cmp hD ho hG hR (Finset.subset_univ K)
  have mem : ∀ i, φ i ∈ K := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let f : J → K := fun i => ⟨φ i, mem i⟩
  have bf : Function.Bijective f := ⟨fun a b q => hφ (congrArg (fun z : K => z.1) q), fun ⟨y, hy⟩ => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hy; exact ⟨i, Subtype.ext hi⟩⟩
  have e2 : gE D o (fs ∘ φ) (sn ∘ φ) ε μ u γ = gE D o (fun e : K => fs e.1) (fun e : K => sn e.1) ε μ u γ :=
    gE_bd o (Equiv.ofBijective f bf) (fun e : K => fs e.1) (fun e : K => sn e.1) ε μ u γ
  rw [gE_univ o fs sn, ← e2] at t
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (cE_nn hD))
  have : (Finset.univ \ K).card ≤ n := (Finset.card_le_card fun e he => by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun i hi => (Finset.mem_sdiff.mp he).2 (hi ▸ mem i)⟩).trans hn
  exact_mod_cast this
include hD hR in
/-- comparison with an embedded family of bonds -/
lemma E_sub {s : FHG.Shape} (h : s.Ok) {I : Type} [Fintype I] (φ : I → Bd s) (hφ : Function.Injective φ) {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} (ho : Function.Injective o)
    (c : S ≃ s.V) {f g : I → S} (hf : ∀ i, bfs (φ i) = c (f i)) (hg : ∀ i, bsn (φ i) = c (g i)) {n : ℕ} (hn : (Finset.univ.filter fun e => ∀ i, φ i ≠ e).card ≤ n) :
    |Esh D ε μ u γ s - gE D o f g ε μ u γ| ≤ cE D * n := by
  have e : gE D o f g ε μ u γ = gE D (ord s) ((bfs (s := s)) ∘ φ) (bsn ∘ φ) ε μ u γ := gE_re o (Equiv.refl I) ε μ u γ hD ho (ord_inj s) c hf hg
  rw [e]; exact edge_sub hD hR (ord_inj s) (gr_ok h) φ hφ (by convert hn)
/-- the open rectangle with the sides of `s` -/
def opn (s : FHG.Shape) : FHG.Shape := ⟨s.a, s.b, false⟩
lemma nb_opn {s : FHG.Shape} {x y : s.V} {j : Bool} (h : (opn s).nb x j = some y) : s.nb x j = some y := by
  cases j
  · obtain ⟨a, ⟨b, c⟩ | ⟨_, b, _⟩⟩ := nb_f h
    · unfold FHG.Shape.nb; rw [if_neg Bool.false_ne_true, dif_pos (show x.2.1 + 1 < s.b from b)]; congr 1; exact Prod.ext a.symm (Fin.ext c.symm)
    · exact absurd b Bool.false_ne_true
  · obtain ⟨a, ⟨b, c⟩ | ⟨_, b, _⟩⟩ := nb_t h
    · unfold FHG.Shape.nb; rw [if_pos rfl, dif_pos (show x.1.1 + 1 < s.a from b)]; congr 1; exact Prod.ext (Fin.ext c.symm) a.symm
    · exact absurd b Bool.false_ne_true
include hD hR in
/-- removing the wrap bonds -/
lemma E_open {s : FHG.Shape} (h : s.Ok) : |Esh D ε μ u γ s - Esh D ε μ u γ (opn s)| ≤ cE D * (s.a + s.b : ℕ) := by
  have k : ∀ e : Bd (opn s), s.nb e.1.1 e.1.2 = some (bsn e) := fun e => nb_opn (bsn_nb e)
  refine E_sub hD hR h (fun e : Bd (opn s) => ⟨e.1, by rw [k]; rfl⟩) (fun e e' q => Subtype.ext (congrArg (fun z : Bd s => z.1) q)) (ord_inj (opn s)) (Equiv.refl _) (fun i => rfl) (fun e => ?_) ?_
  · have := bsn_nb (s := s) ⟨e.1, by rw [k]; rfl⟩; exact Option.some.inj (this.symm.trans (k e))
  · refine le_trans ?_ (miss_open s.a s.b)
    unfold miss; refine Finset.card_le_card_of_injOn (fun e => e.1) ?_ fun e _ e' _ q => Subtype.ext q
    intro e he; rw [Finset.mem_coe, Finset.mem_filter] at he ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    by_contra q; exact he.2 ⟨e.1, Option.isSome_iff_ne_none.mpr q⟩ rfl
/-- the tiles of a rectangle -/
def e3d {A a B b L M : ℕ} (h : A * a = L) (h' : B * b = M) : (Fin A × Fin B) × (Fin a × Fin b) ≃ Fin L × Fin M :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (e1d h) (e1d h'))
include hD hR in
/-- **a large rectangle and its tiles** -/
lemma E_tiles {A a B b L M : ℕ} (h : A * a = L) (h' : B * b = M) (hL : 1 ≤ L) (hM : 1 ≤ M) :
    |Esh D ε μ u γ ⟨L, M, false⟩ - (A * B : ℕ) * Esh D ε μ u γ ⟨a, b, false⟩| ≤ cE D * ((A * B) * (a + b) : ℕ) := by
  have hc : (Fintype.card (Fin A × Fin B) : ℝ) = (A * B : ℕ) := by simp
  have t := gE_tile (T := Fin A × Fin B) hD (ord ⟨a, b, false⟩) (bfs (s := ⟨a, b, false⟩)) bsn ε μ u γ
  rw [hc] at t; unfold Esh at *; rw [← t]
  let big : FHG.Shape := ⟨L, M, false⟩
  let sm : FHG.Shape := ⟨a, b, false⟩
  have k : ∀ (t : Fin A × Fin B) (x y : sm.V) j, sm.nb x j = some y → big.nb (e3d h h' (t, x)) j = some (e3d h h' (t, y)) := fun t x y j q => by
    cases j
    · obtain ⟨p, ⟨r, c⟩ | ⟨_, r, _⟩⟩ := nb_f q
      · unfold FHG.Shape.nb; rw [if_neg Bool.false_ne_true, dif_pos (show (e3d h h' (t, x)).2.1 + 1 < M from ar1 h' t.2.2 r)]; congr 1
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · show x.1.1 + a * t.1.1 = y.1.1 + a * t.1.1; rw [p]
        · show x.2.1 + b * t.2.1 + 1 = y.2.1 + b * t.2.1; omega
      · exact absurd r Bool.false_ne_true
    · obtain ⟨p, ⟨r, c⟩ | ⟨_, r, _⟩⟩ := nb_t q
      · unfold FHG.Shape.nb; rw [if_pos rfl, dif_pos (show (e3d h h' (t, x)).1.1 + 1 < L from ar1 h t.1.2 r)]; congr 1
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · show x.1.1 + a * t.1.1 + 1 = y.1.1 + a * t.1.1; omega
        · show x.2.1 + b * t.2.1 = y.2.1 + b * t.2.1; rw [p]
      · exact absurd r Bool.false_ne_true
  have k2 : ∀ p : (Fin A × Fin B) × Bd sm, big.nb (e3d h h' (p.1, p.2.1.1)) p.2.1.2 = some (e3d h h' (p.1, bsn p.2)) := fun p => k _ _ _ _ (bsn_nb p.2)
  refine E_sub (s := big) hD hR (by unfold FHG.Shape.Ok; exact ⟨hL, hM⟩) (fun p : (Fin A × Fin B) × Bd sm => ⟨(e3d h h' (p.1, p.2.1.1), p.2.1.2), by rw [k2]; rfl⟩) ?_ (oXx_inj (ord_inj sm)) (e3d h h') (fun i => rfl) (fun p => ?_) ?_
  · intro p p' q
    have q1 := congrArg Subtype.val q; obtain ⟨q1, q2⟩ := Prod.mk.inj q1
    have q3 := (e3d h h').injective q1; obtain ⟨q3, q4⟩ := Prod.mk.inj q3
    exact Prod.ext q3 (Bd_ext q4 q2)
  · have := bsn_nb (s := big) ⟨(e3d h h' (p.1, p.2.1.1), p.2.1.2), by rw [k2]; rfl⟩; exact Option.some.inj (this.symm.trans (k2 p))
  · have cd : ((Finset.univ : Finset (Fin A × Fin B)) ×ˢ (Finset.univ.filter fun p : sm.V × Bool => sm.nb p.1 p.2 = none)).card ≤ A * B * (a + b) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul_left _ (miss_open a b)
    refine le_trans ?_ cd
    refine Finset.card_le_card_of_injOn (fun e => (((e3d h h').symm e.1.1).1, (((e3d h h').symm e.1.1).2, e.1.2))) ?_ ?_
    · intro e he; rw [Finset.mem_coe, Finset.mem_filter] at he
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter]; refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      by_contra q
      refine he.2 (((e3d h h').symm e.1.1).1, ⟨(((e3d h h').symm e.1.1).2, e.1.2), Option.isSome_iff_ne_none.mpr q⟩) (Bd_ext ?_ rfl)
      exact (e3d h h').apply_symm_apply _
    · intro e _ e' _ q
      obtain ⟨q1, q2⟩ := Prod.mk.inj q; obtain ⟨q2, q3⟩ := Prod.mk.inj q2
      exact Bd_ext ((e3d h h').symm.injective (Prod.ext q1 q2)) q3
include hD hR in
/-- **energies per plaquette of two shapes** -/
theorem E_pair {s s' : FHG.Shape} (h : s.Ok) (h' : s'.Ok) : |Esh D ε μ u γ s / s.N - Esh D ε μ u γ s' / s'.N| ≤ 2 * cE D * (s.inv + s'.inv) := by
  have pos : ∀ {s : FHG.Shape}, s.Ok → 1 ≤ s.a ∧ 1 ≤ s.b := fun {s} h => by unfold FHG.Shape.Ok at h; split_ifs at h <;> omega
  have c0 := cE_nn hD
  set B := Esh D ε μ u γ ⟨s.a * s'.a, s.b * s'.b, false⟩ with hB
  have one : ∀ {s s' : FHG.Shape} (h : s.Ok) (h' : s'.Ok), |Esh D ε μ u γ ⟨s.a * s'.a, s.b * s'.b, false⟩ / (s.N * s'.N) - Esh D ε μ u γ s / s.N| ≤ 2 * cE D * s.inv := fun {s s'} h h' => by
    obtain ⟨a1, b1⟩ := pos h; obtain ⟨a2, b2⟩ := pos h'
    have t := E_tiles hD hR (A := s'.a) (a := s.a) (B := s'.b) (b := s.b) (mul_comm _ _) (mul_comm _ _) (Nat.mul_pos a1 a2) (Nat.mul_pos b1 b2)
    have w := E_open hD hR h
    have ra : (0:ℝ) < s.a := by exact_mod_cast a1
    have rb : (0:ℝ) < s.b := by exact_mod_cast b1
    have ra' : (0:ℝ) < s'.a := by exact_mod_cast a2
    have rb' : (0:ℝ) < s'.b := by exact_mod_cast b2
    push_cast at t w
    set X := Esh D ε μ u γ ⟨s.a * s'.a, s.b * s'.b, false⟩
    set Y := Esh D ε μ u γ s
    set Z := Esh D ε μ u γ (opn s) with hZ
    have t : |X - s'.a * s'.b * Z| ≤ cE D * (s'.a * s'.b * (s.a + s.b)) := t
    have e : X / (s.N * s'.N) - Y / s.N = (X - s'.a * s'.b * Z) / (s.N * s'.N) - (Y - Z) / s.N := by unfold FHG.Shape.N; field_simp; ring
    have n1 : 0 < s.N := by unfold FHG.Shape.N; positivity
    have n2 : 0 < s'.N := by unfold FHG.Shape.N; positivity
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos n1, abs_of_pos (mul_pos n1 n2)]
    have f1 := div_le_div_of_nonneg_right t (mul_pos n1 n2).le; have f2 := div_le_div_of_nonneg_right w n1.le
    have g1 : cE D * (s'.a * s'.b * (s.a + s.b)) / (s.N * s'.N) = cE D * s.inv := by unfold FHG.Shape.N FHG.Shape.inv; field_simp; ring
    have g2 : cE D * ((s.a:ℝ) + s.b) / s.N = cE D * s.inv := by unfold FHG.Shape.N FHG.Shape.inv; field_simp; ring
    rw [g1] at f1; rw [g2] at f2; linarith
  have a := one h h'; have b := one h' h
  rw [mul_comm s'.a, mul_comm s'.b, mul_comm s'.N, ← hB] at b; rw [← hB] at a
  rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]
end en
end FH.HX.Pm
#print axioms FH.HX.Pm.E_pair
