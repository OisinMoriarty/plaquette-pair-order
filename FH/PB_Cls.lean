/-
FH.PB_Cls: **the class of path models of Part C, corrected.** Three clauses of FH.C_Defs / FH.C_Stmt cannot hold for the path model of the text:
(1) `PM.Ko X ω` reads the cube through its set of cells only. The text (C2), (C15) needs `K_o` = number of INTERIOR moves (l. 988). Two cubes with the same cells and different time faces: the moves between the faces are exterior for one
    (then `Crude.cube` at that record forces `Ko` to be bounded) and interior for the other (then `Base.wchg` forces `Ko` to count them). Here `Ki : M.Cb → M.Hist → ℕ` and `Kt : M.Hist → ℕ` are separate data.
(2) `LC` asks (C12) for EVERY finite set of markers; the text only for mark lists of B.D3. Here for the lists with a property `ok X G` ("marks of primitives with disjoint footprints in `X`"), which holds for the marks of every label where its coefficient is not zero.
(3) (`Base.plain`, see FH.PB_False: a condition on the marker type, no change here.)
`C_10K` is Proposition C.10 for this class; `C_10_of_K`: it implies the old `C_10`. PROVED here: `ok_new` (the property `ok` goes to the new family), `C_6g` (Lemma C.6 from the geometry alone), `pre2` (all stages). No axioms, no `sorry`.
-/
import FH.W_C17
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.PB
open FH FH.C FH.BR FH.B Classical

/-- `FH.BR.C_6_holds` with the only facts on the model that its proof reads: triangle inequality, symmetry, diameters and sizes of balls -/
theorem C_6g : ∀ c : Cst, c.Ok → ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ → ∀ (M : PM) (g : ℝ), (∀ x y z, M.dist x z ≤ M.dist x y + M.dist y z) → (∀ x y, M.dist x y = M.dist y x) →
    (∀ a ρ, 0 ≤ ρ → M.diam (M.B a ρ) ≤ 2 * ρ + 1) → (∀ a ρ, 1 ≤ ρ → ((M.B a ρ).card : ℝ) ≤ c.Cv * ρ ^ 3) →
    ∀ (j : ℕ) (U : Pot M) (F : Fam M g) (ε' : ℝ), (∀ a, C10 c R₀ j (F.lab a)) →
      ∀ a, C10 c R₀ (j + 1) ((newFam U F (c.Rj R₀ j) (2 ^ j) j c.c₀ ε').lab a) := by
  intro c hc
  refine ⟨max 1 c.r₀, ?_⟩
  intro R₀ hR₀ M g htri hsymm hbal hcard j U F ε' h10
  set R := c.Rj R₀ j with hRdef
  set W : ℕ := 2 ^ j
  have hϱ : (134 * 200 : ℝ) ≤ c.ϱ := hc.r.1
  have ϱ1 : 1 ≤ c.ϱ := by linarith
  have hR0 : 1 ≤ R₀ := (le_max_left _ _).trans hR₀
  have hRR : R₀ ≤ R := le_mul_of_one_le_right (by linarith) (one_le_pow₀ ϱ1)
  have hR : 1 ≤ R := hR0.trans hRR
  have hr : c.r₀ ≤ R := (le_max_right _ _).trans (hR₀.trans hRR)
  have R0 : 0 < R := by linarith
  have hR' : c.Rj R₀ (j + 1) = c.ϱ * R := by simp only [hRdef, Cst.Rj, pow_succ]; ring
  have hW : (1 : ℝ) ≤ ((W : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have W0 : (0 : ℝ) < W := by linarith
  have hWp : ((2 : ℝ) ^ j) = (W : ℝ) := by simp [W]
  have hWp' : ((2 : ℝ) ^ (j + 1)) = 2 * (W : ℝ) := by rw [pow_succ, hWp]; ring
  have hCv : 1 ≤ c.Cv := hc.v
  have hG : GeoConst c.Cv c.ϱ c.K := ⟨hCv, hc.K1, hϱ, hc.r.2.1, hc.r.2.2.2⟩
  -- old labels
  have old : ∀ a, (W : ℝ) ≤ (F.lab a).m ∧ M.diam (F.lab a).S ≤ 1 / 200 * R * ((F.lab a).m / W) ∧ ((F.lab a).S.card : ℝ) ≤ R ^ 3 * ((F.lab a).m / W) ∧
      (F.lab a).fsum ≤ 1 / 8 * R ^ (3 / 2 : ℝ) * ((F.lab a).m / W) ∧ ∀ i, c.r₀ ≤ (F.lab a).r i ∧ (F.lab a).r i ≤ R / c.ϱ := by
    intro a
    obtain ⟨h1, h2, h3, h4, h5⟩ := h10 a
    rw [hWp] at h2 h3 h4
    exact ⟨by exact_mod_cast h1, h2, h3, h4, h5⟩
  have hball : ∀ a : M.Pt, M.diam (M.B a (32 * R)) ≤ 67 * R ∧ ((M.B a (32 * R)).card : ℝ) ≤ 2 * c.Cv * 33 ^ 3 * R ^ 3 := by
    intro a
    refine ⟨(hbal a (32 * R) (by positivity)).trans (by linarith), (hcard a (32 * R) (by linarith)).trans ?_⟩
    have : 0 ≤ c.Cv * R ^ 3 := by positivity
    nlinarith
  have q1 : ∀ m : ℝ, (W : ℝ) ≤ m → 1 ≤ m / W := fun m h => by rwa [le_div_iff₀ W0, one_mul]
  -- enlarged footprints
  have tilde : ∀ a, M.diam (tS R W (F.lab a)) ≤ 67 * R * ((F.lab a).m / W) ∧ ((tS R W (F.lab a)).card : ℝ) ≤ 2 * c.Cv * 33 ^ 3 * R ^ 3 * ((F.lab a).m / W) := by
    intro a
    obtain ⟨o1, o2, o3, _, _⟩ := old a
    have q := q1 _ o1
    unfold tS; split
    · obtain ⟨b1, b2⟩ := hball (F.lab a).anchor
      exact ⟨b1.trans (le_mul_of_one_le_right (by positivity) q), b2.trans (le_mul_of_one_le_right (by positivity) q)⟩
    · refine ⟨o2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)), o3.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))⟩
      have : 0 < R ^ 3 := by positivity
      nlinarith
  -- from numbers to (C10) at `j+1`
  have fin : ∀ (L : Label M g) (m₀ : ℝ), 0 ≤ m₀ → m₀ ≤ L.m → 2 * W ≤ L.m → M.diam L.S ≤ 67 * R * m₀ / W → (L.S.card : ℝ) ≤ 2 * c.Cv * 33 ^ 3 * R ^ 3 * m₀ / W →
      L.fsum ≤ 1 / 8 * (c.ϱ * R) ^ (3 / 2 : ℝ) * (L.m / (2 * W)) → (∀ i, c.r₀ ≤ L.r i ∧ L.r i ≤ R) → C10 c R₀ (j + 1) L := by
    intro L m₀ h0 h1 h2 h3 h4 h5 h6
    have hs := C_6_step hG hR hW h0 h1 h3 h4 (F := 0) (by positivity)
    unfold C10; rw [hR', hWp']
    refine ⟨by rw [pow_succ, mul_comm]; exact h2, hs.1, hs.2.1, h5, fun i => ⟨(h6 i).1, ?_⟩⟩
    rw [mul_comm, mul_div_assoc, div_self (by linarith), mul_one]; exact (h6 i).2
  have rold : ∀ a i, c.r₀ ≤ (F.lab a).r i ∧ (F.lab a).r i ≤ R := fun a i => ⟨((old a).2.2.2.2 i).1, ((old a).2.2.2.2 i).2.trans (div_le_self R0.le ϱ1)⟩
  -- an old flag sum in the new budget
  have fold : ∀ (x m₀ m : ℝ), m₀ ≤ m → 0 ≤ m₀ → x ≤ 1 / 8 * R ^ (3 / 2 : ℝ) * (m₀ / W) → x ≤ 1 / 8 * (c.ϱ * R) ^ (3 / 2 : ℝ) * (m / (2 * W)) := fun x m₀ m h h0 hx => by
    exact (C_6_step (D := 0) (S := 0) hG hR hW h0 h (by positivity) (by positivity) (by rw [mul_div_assoc]; exact hx)).2.2
  have hint := C_6_int U F R W j c.c₀ ε' fun a => by have := (h10 a).1; exact this
  · rintro (cl | a | ⟨k, a⟩)
    · -- clusters
      obtain ⟨⟨n, p⟩, hn, hcon, hdj⟩ := cl
      have hm : ∀ i, (((p i).asLabel U F R W c.c₀).m : ℕ) = (p i).lab.m := fun i => by cases p i <;> rfl
      have pt : ∀ i, M.diam (tS R W (p i).lab) ≤ 67 * R * ((p i).lab.m / W) ∧ ((tS R W (p i).lab).card : ℝ) ≤ 2 * c.Cv * 33 ^ 3 * R ^ 3 * ((p i).lab.m / W) := fun i => by
        cases h : p i with
        | inl a => exact tilde a
        | inr a => exact tilde a.1
      have em : ((∑ i, ((p i).asLabel U F R W c.c₀).m : ℕ) : ℝ) = ∑ i, ((p i).lab.m : ℝ) := by push_cast; exact Finset.sum_congr rfl fun i _ => by rw [hm]
      have m0 : 0 ≤ ∑ i, ((p i).lab.m : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      refine fin _ (∑ i, ((p i).lab.m : ℝ)) m0 em.ge (hint (.inl ⟨⟨n, p⟩, hn, hcon, hdj⟩)) ?_ ?_ ?_ ?_
      · refine (diam_union htri hsymm (fun i => tS R W (p i).lab) hcon).trans ((Finset.sum_le_sum fun i _ => (pt i).1).trans (le_of_eq ?_))
        rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
      · refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
        push_cast
        refine (Finset.sum_le_sum fun i _ => (pt i).2).trans (le_of_eq ?_)
        rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
      · refine fold _ (∑ i, ((p i).lab.m : ℝ)) _ em.ge m0 ?_
        have e : (cluster U F R W c.c₀ ⟨⟨n, p⟩, hn, hcon, hdj⟩).fsum = ∑ i, ((p i).asLabel U F R W c.c₀).fsum := by
          unfold Label.fsum cluster; exact Fintype.sum_sigma _
        show (cluster U F R W c.c₀ ⟨⟨n, p⟩, hn, hcon, hdj⟩).fsum ≤ _
        rw [e, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        cases h : p i with
        | inl a => exact (old a).2.2.2.1
        | inr a =>
          show ∑ i : Empty, _ ≤ _
          rw [Finset.univ_eq_empty, Finset.sum_empty]; positivity
      · rintro ⟨i, f⟩
        have : ∀ (q : Particle F W) (f : (q.asLabel U F R W c.c₀).nF), c.r₀ ≤ (q.asLabel U F R W c.c₀).r f ∧ (q.asLabel U F R W c.c₀).r f ≤ R := by
          rintro (a | a) f
          · exact rold a f
          · exact f.elim
        exact this (p i) f
    · -- ineligible singletons
      obtain ⟨o1, o2, o3, o4, _⟩ := old a.1
      have q := q1 _ o1
      have R3 : 0 < R ^ 3 := by positivity
      refine fin (F.lab a.1) (F.lab a.1).m (Nat.cast_nonneg _) le_rfl (not_lt.1 a.2) ?_ ?_ (fold _ _ _ le_rfl (Nat.cast_nonneg _) o4) (rold a.1)
      · rw [mul_div_assoc]; exact o2.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      · rw [mul_div_assoc]; exact o3.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))
    · -- eligible singletons: kinds 3, 4, 5
      have o := old a.1
      obtain ⟨o1, o2, o3, o4, _⟩ := o
      have q := q1 _ o1
      obtain ⟨b1, b2⟩ := hball (F.lab a.1).anchor
      have m0 : (0 : ℝ) ≤ (F.lab a.1).m := Nat.cast_nonneg _
      have hi := hint (.inr (.inr (k, a)))
      have dS : M.diam (M.B (F.lab a.1).anchor (32 * R)) ≤ 67 * R * (F.lab a.1).m / W := by
        rw [mul_div_assoc]; exact b1.trans (le_mul_of_one_le_right (by positivity) q)
      have cS : ((M.B (F.lab a.1).anchor (32 * R)).card : ℝ) ≤ 2 * c.Cv * 33 ^ 3 * R ^ 3 * (F.lab a.1).m / W := by
        rw [mul_div_assoc]; exact b2.trans (le_mul_of_one_le_right (by positivity) q)
      have mle : ((F.lab a.1).m : ℝ) ≤ (((F.lab a.1).m + W : ℕ) : ℝ) := by push_cast; linarith
      have m2 : 2 * W ≤ (F.lab a.1).m + W := by have : W ≤ (F.lab a.1).m := by exact_mod_cast o1
                                                omega
      show C10 c R₀ (j + 1) (if k = 0 then failed R W (F.lab a.1) else if k = 1 then trueRes U F R W j ε' (F.lab a.1) else dumRes U F R W j c.c₀ ε' (F.lab a.1))
      split
      · refine fin (failed R W (F.lab a.1)) _ m0 mle m2 dS cS ?_ (fun _ => ⟨hr, le_rfl⟩)
        have hf : (failed R W (F.lab a.1)).fsum = R ^ (3 / 2 : ℝ) := by show ∑ _i : Unit, R ^ (3 / 2 : ℝ) = _; simp
        rw [hf]
        refine C_6_failed hϱ hR ?_
        rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast m2
      · split
        · exact fin (trueRes U F R W j ε' (F.lab a.1)) _ m0 mle m2 dS cS (fold _ _ _ mle m0 o4) (rold a.1)
        · refine fin (dumRes U F R W j c.c₀ ε' (F.lab a.1)) _ m0 mle m2 dS cS ?_ (fun i => i.elim)
          show ∑ i : Empty, _ ≤ _
          rw [Finset.univ_eq_empty, Finset.sum_empty]; positivity

/-! ## the class -/
/-- (C2) with the number of interior moves -/
structure Crude2 (M : PM) (Ki : M.Cb → M.Hist → ℕ) (Kt : M.Hist → ℕ) (g Cn ys : ℝ) : Prop where
  cube : ∀ Q e G y, ‖y‖ ≤ ys → 1 ≤ M.side Q → (g = 0 → M.net Q e = 0) →
    gPow g (M.net Q e) * ∫⁻ ω, er (‖M.wi Q y ω‖ * Real.exp (Ki Q ω)) ∂M.ker g Q G e ≤ er (Real.exp (Cn * M.side Q ^ 3))
  tot : ∀ G y, ‖y‖ ≤ ys → ∫⁻ ω, er (‖M.w y ω‖ * Real.exp (Kt ω)) ∂M.mu g G ≤ er (Real.exp (Cn * Fintype.card M.Cell))
/-- the elementary geometry of the cells -/
structure Bgeo (M : PM) : Prop where
  dist0 : ∀ x, M.dist x x = 0
  symm : ∀ x y, M.dist x y = M.dist y x
  tri : ∀ x y z, M.dist x z ≤ M.dist x y + M.dist y z
  near : ∀ x y, M.touch x y → M.dist x y ≤ 1
  ball : ∀ a ρ, 0 ≤ ρ → M.diam (M.B a ρ) ≤ 2 * ρ + 1
  mono : ∀ a ρ ρ', ρ ≤ ρ' → M.B a ρ ⊆ M.B a ρ'
/-- marks, densities at `y = 0` and at real `y`, walls without markers near them -/
structure Balg (M : PM) : Prop where
  k0 : M.kE ∅ = 0
  kadd : ∀ G G', Disjoint G G' → M.kE (G ∪ G') = M.kE G + M.kE G'
  w0 : ∀ ω, M.w 0 ω = 1
  wi0 : ∀ Q ω, M.wi Q 0 ω = 1
  wreal : ∀ Q ω (y : Fin 4 → ℝ), (M.wi Q (fun i => (y i : ℂ)) ω).im = 0
  plain : ∀ Q ω G, (∀ z ∈ G, 4 < M.depth Q (M.mcell z) ∨ M.mcell z ∉ M.cells Q) → M.plain Q (M.ext Q ω G)
/-- the other clauses of `FH.C.Base` -/
structure Bana (M : PM) (Ki : M.Cb → M.Hist → ℕ) (Kt : M.Hist → ℕ) (g : ℝ) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (C₅ : ℝ) : Prop where
  bconn : ∀ a ρ, 1 ≤ ρ → M.conn (M.B a ρ)
  wmeas : ∀ y, Measurable (M.w y) ∧ ∀ Q, Measurable (M.wi Q y) ∧ Measurable (M.wo Q y)
  winz : ∀ Q ω, DifferentiableOn ℂ (fun y => M.wi Q y ω) (Metric.ball 0 (1 / 8))
  wchg : ∀ Q ω (y : Fld), ‖y‖ ≤ 1 / 8 → 1 ≤ M.side Q → ∃ ζ : ℂ, M.wi Q y ω = Complex.exp ζ ∧ ‖ζ‖ ≤ C₅ * ‖y‖ * (Ki Q ω + M.side Q ^ 3)
  Kmeas : (∀ Q, Measurable (Ki Q)) ∧ Measurable Kt
  mI : ∀ G, MeasurableSet {p : M.Cb × M.Hist | M.adm g p.1 (M.ext p.1 p.2 G)}
  mext : ∀ G, Measurable fun p : M.Cb × M.Hist => M.ext p.1 p.2 G
  mker : ∀ G, Measurable fun p : M.Cb × M.Ext => M.ker g p.1 G p.2
  mwi : ∀ y, Measurable fun p : M.Cb × M.Hist => M.wi p.1 y p.2
  mcells : ∀ z, MeasurableSet {Q | z ∈ M.cells Q}
  fin : ∀ G, IsFiniteMeasure (M.mu g G)
  off : ∀ Q ω ω' G G', M.ext Q ω G = M.ext Q ω' G' → ∀ X, Disjoint X (M.cells Q) → Same M agree X (ω, G) (ω', G')
  local_ : ∀ Q X p q, M.cells Q ⊆ X → Same M agree X p q → M.adm g Q (M.ext Q p.1 p.2) = M.adm g Q (M.ext Q q.1 q.2)
structure Mod2 (M : PM) (Ki : M.Cb → M.Hist → ℕ) (Kt : M.Hist → ℕ) (g : ℝ) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (C₅ R₁ : ℝ) : Prop where
  rate : 0 ≤ g ∧ g ≤ 1
  cut : CutR M g
  crude : Crude2 M Ki Kt g c.Cn c.ys
  geo : Geo M c.Cv R₁
  bgeo : Bgeo M
  balg : Balg M
  bana : Bana M Ki Kt g agree C₅
/-- **(LC_j)** for the mark lists with the property `ok` -/
structure LCr (M : PM) (ok : Finset M.Cell → ML M → Prop) (g R : ℝ) (U : Pot M) (r₀ K Ccl ccl Clow : ℝ) : Prop where
  C12 : ∀ Q e, R ≤ M.side Q → M.side Q ≤ 2 * R → M.adm g Q e → M.plain Q e → ∀ (G : ML M) (n : ℕ) (x : Fin n → M.Pt) (r : Fin n → ℝ), ok (M.cells Q) G →
    (∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) → (∀ i, r₀ ≤ r i ∧ r i ≤ M.side Q / K) →
    (∀ i, ∀ z ∈ M.B (x i) (16 * r i), z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q z) →
    (∀ i j, i ≠ j → Disjoint (M.B (x i) (16 * r i)) (M.B (x j) (16 * r j))) →
    ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω G).re) * ∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i)) ∂M.ker g Q G e ≤
      (∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e) * er (Real.exp (Ccl * M.kE G - ccl * ∑ i, r i ^ (3 / 2 : ℝ)))
  C13 : ∀ Q e, R ≤ M.side Q → M.side Q ≤ 2 * R → M.adm g Q e → M.plain Q e → (g = 0 → M.net Q e = 0) ∧
    er (Real.exp (-(Clow * M.side Q ^ 3))) ≤ gPow g (M.net Q e) * ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e
/-- the property `ok X G` of mark lists: `G` is a list of marks whose primitives have disjoint footprints inside `X` -/
structure OkC {M : PM} (ok : Finset M.Cell → ML M → Prop) : Prop where
  empty : ok ∅ ∅
  mono : ∀ X X' G, X ⊆ X' → ok X G → ok X' G
  union : ∀ X X' G G', Disjoint X X' → ok X G → ok X' G' → ok (X ∪ X') (G ∪ G')
/-- the marks of `L` have the property wherever the coefficient is not zero -/
def Lok {M : PM} {g : ℝ} (ok : Finset M.Cell → ML M → Prop) (L : Label M g) : Prop := ∀ ω G θ s y, L.f ω G θ s y ≠ 0 → ok L.S (L.marks θ)
structure Start2 {M : PM} {g : ℝ} (ok : Finset M.Cell → ML M → Prop) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (U : Pot M) (F : Fam M g) : Prop where
  per : 200 * c.Rj R₀ j ≤ M.per
  lc : LCr M ok g (c.Rj R₀ j) U c.r₀ c.K c.Ccl c.ccl c.Clow
  lab : ∀ a, (F.lab a).Ok agree c.κ (c.del R₀ j) ∧ C10 c R₀ j (F.lab a)
  okm : ∀ a, Lok ok (F.lab a)
  pot : PotOkC agree c R₀ j U
  c17 : FH.C.C17 c R₀ j U
  B : BLe c F (c.lam R₀ j) 1
/-- **Proposition C.10** for the corrected class. NAMED -/
def C_10K : Prop := ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₄₀ : ℝ, ∀ (c : Cst) (C₅ : ℝ), c.Ok → c.Cv = Cv → C₄₀ ≤ c.C4 → ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ →
  ∀ (M : PM) (Ki : M.Cb → M.Hist → ℕ) (Kt : M.Hist → ℕ) (g : ℝ) agree, Mod2 M Ki Kt g agree c C₅ R₀ → ∀ (ok : Finset M.Cell → ML M → Prop), OkC ok → ∀ (j : ℕ) (U : Pot M) (F : Fam M g), Start2 ok agree c R₀ j U F →
    let V := Vpot U F (c.Rj R₀ j) (2 ^ j) j
    let F' := newFam U F (c.Rj R₀ j) (2 ^ j) j c.c₀ (c.eps R₀ j)
    FH.C.C17 c R₀ (j + 1) (U.add V) ∧ PotOkC agree c R₀ (j + 1) (U.add V) ∧ (∀ a, (F'.lab a).Ok agree c.κ (c.del R₀ (j + 1))) ∧
      BLe c F' (c.lam R₀ (j + 1)) (5 / c.Rj R₀ j ^ 50) ∧ 5 / c.Rj R₀ j ^ 50 ≤ 1
/-- the new statement is at least as strong as the old one (on models with `CutR`) -/
theorem C_10_of_K (h : C_10K) : FH.W.C_10R := by
  intro Cv hv
  obtain ⟨a, h⟩ := h Cv hv
  refine ⟨a, fun c C₅ h1 h2 h3 => ?_⟩
  obtain ⟨b, h⟩ := h c C₅ h1 h2 h3
  refine ⟨b, fun R₀ hR M g agree hM hcut j U F st => ?_⟩
  have B := hM.base
  refine h R₀ hR M (fun Q => M.Ko (M.cells Q)) (M.Ko Finset.univ) g agree
    ⟨hM.rate, hcut, ⟨hM.crude.cube, hM.crude.tot⟩, hM.geo, ⟨B.dist0, B.symm, B.tri, B.near, B.ball, B.mono⟩, ⟨B.k0, B.kadd, B.w0, B.wi0, B.wreal, B.plain⟩,
      ⟨B.bconn, B.wmeas, B.winz, B.wchg, ⟨fun Q => B.Kmeas _, B.Kmeas _⟩, B.mI, B.mext, B.mker, B.mwi, B.mcells, B.fin, B.off, B.local_⟩⟩ (fun _ _ => True) ⟨trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩ j U F
    ⟨st.per, ⟨fun Q e a b c d G n x r _ => st.lc.C12 Q e a b c d G n x r, st.lc.C13⟩, st.lab, fun _ _ _ _ _ _ _ => trivial, st.pot, st.c17, st.B⟩

/-! ## the marks of the new family -/
theorem ok_new {M : PM} {g : ℝ} {ok : Finset M.Cell → ML M → Prop} (hk : OkC ok) (U : Pot M) (F : Fam M g) (R : ℝ) (W j : ℕ) (c₀ ε' : ℝ) (h : ∀ a, Lok ok (F.lab a))
    (hS : ∀ a, Elig W (F.lab a) → (F.lab a).S ⊆ M.B (F.lab a).anchor (32 * R)) : ∀ a, Lok ok ((newFam U F R W j c₀ ε').lab a) := by
  have e0 : ∀ X, ok X ∅ := fun X => hk.mono _ _ _ (Finset.empty_subset X) hk.empty
  rintro (cl | a | ⟨k, a⟩)
  · obtain ⟨⟨n, p⟩, hn, hcon, hdj⟩ := cl
    intro ω G θ s y hf
    have hf' : ((n.factorial : ℂ)⁻¹) * ∏ i, ((p i).asLabel U F R W c₀).f ω G (θ i) (fun k => s ⟨i, k⟩) y ≠ 0 := hf
    have hi : ∀ i, ((p i).asLabel U F R W c₀).f ω G (θ i) (fun k => s ⟨i, k⟩) y ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hf') i (Finset.mem_univ _)
    -- the old footprint of a true member, nothing for a dummy
    let X : Particle F W → Finset M.Cell := fun q => if q.tru = true then q.lab.S else ∅
    have o1 : ∀ i, ok (X (p i)) (((p i).asLabel U F R W c₀).marks (θ i)) := fun i => by
      have aux : ∀ (q : Particle F W) t s', (q.asLabel U F R W c₀).f ω G t s' y ≠ 0 → ok (X q) ((q.asLabel U F R W c₀).marks t) := by
        rintro (a | a) t s' h'
        · exact h a ω G t s' y h'
        · exact e0 _
      exact aux (p i) _ _ (hi i)
    have xj : ∀ i i', i ≠ i' → Disjoint (X (p i)) (X (p i')) := fun i i' hne => by
      simp only [X]
      by_cases h1 : (p i).tru = true
      · by_cases h2 : (p i').tru = true
        · rw [if_pos h1, if_pos h2]; exact hdj i i' hne h1 h2
        · rw [if_neg h2]; exact Finset.disjoint_empty_right _
      · rw [if_neg h1]; exact Finset.disjoint_empty_left _
    have key : ∀ I : Finset (Fin n), ok (I.biUnion fun i => X (p i)) (I.biUnion fun i => ((p i).asLabel U F R W c₀).marks (θ i)) := fun I => by
      induction I using Finset.induction_on with
      | empty => exact hk.empty
      | insert i I hi ih =>
        rw [Finset.biUnion_insert, Finset.biUnion_insert]
        exact hk.union _ _ _ _ ((Finset.disjoint_biUnion_right _ _ _).2 fun i' hi' => xj i i' fun e => hi (e ▸ hi')) (o1 i) ih
    show ok (Finset.univ.biUnion fun i => tS R W (p i).lab) (Finset.univ.biUnion fun i => ((p i).asLabel U F R W c₀).marks (θ i))
    refine hk.mono _ _ _ (Finset.biUnion_mono fun i _ => ?_) (key Finset.univ)
    simp only [X]
    cases p i with
    | inr a => exact Finset.empty_subset _
    | inl a =>
      show (F.lab a).S ⊆ tS R W (F.lab a)
      unfold tS; split
      · next e => exact hS a e
      · exact Finset.Subset.refl _
  · exact h a.1
  · show Lok ok (if k = 0 then failed R W (F.lab a.1) else if k = 1 then trueRes U F R W j ε' (F.lab a.1) else dumRes U F R W j c₀ ε' (F.lab a.1))
    split
    · intro ω G θ s y hf; exact hk.mono _ _ _ (hS a.1 a.2) (h a.1 ω G θ.1 θ.2 y (left_ne_zero_of_mul hf))
    · split
      · intro ω G θ s y hf; exact hk.mono _ _ _ (hS a.1 a.2) (h a.1 ω G θ.1 s y (left_ne_zero_of_mul hf))
      · intro ω G θ s y hf; exact e0 _

/-! ## all stages -/
structure Pre2 {M : PM} {g : ℝ} (ok : Finset M.Cell → ML M → Prop) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (U : Pot M) (F : Fam M g) : Prop where
  pre : Pre agree c R₀ j U F
  okm : ∀ a, Lok ok (F.lab a)
/-- the class of families and potentials at all stages `k ≤ i + 1`, from C.10 -/
theorem pre2 (h10 : C_10K) : ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₄₀ : ℝ, ∀ (c : Cst) (C₅ Cr : ℝ), c.Ok → c.Cv = Cv → C₄₀ ≤ c.C4 → ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ →
    ∀ (P : PM) (Ki : P.Cb → P.Hist → ℕ) (Kt : P.Hist → ℕ) (g : ℝ) (agree) (F₀ : Fam P g) (winds : Label P g → Prop) (Zex : Fld → ℂ) (ok : Finset P.Cell → ML P → Prop) (i : ℕ), Mod2 P Ki Kt g agree c C₅ R₀ → OkC ok →
      Input0 agree c (c.lam R₀ 0) Cr winds Zex F₀ → (∀ a, Lok ok (F₀.lab a)) → 200 * c.Rj R₀ i ≤ P.per →
      (∀ k ≤ i, LCr P ok g (c.Rj R₀ k) (stage c R₀ F₀ k).1 c.r₀ c.K c.Ccl c.ccl c.Clow) →
      ∀ k ≤ i + 1, Pre2 ok agree c R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 := by
  intro Cv hCv
  obtain ⟨C₄₀, h10⟩ := h10 Cv hCv
  refine ⟨C₄₀, fun c C₅ Cr hc hv h4 => ?_⟩
  obtain ⟨a3, h6⟩ := C_6g c hc
  obtain ⟨a5, h10⟩ := h10 c C₅ hc hv h4
  refine ⟨max 1 (max a3 (max a5 (200 * Cr))), le_max_left _ _, fun R₀ hR P Ki Kt g agree F₀ winds Zex ok i hM hk hI hm hper hl k => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨r1, r3, r5, r6⟩ := hR
  have hϱ : 1 ≤ c.ϱ := by linarith [hc.r.1]
  have e0 : c.Rj R₀ 0 = R₀ := by simp [Cst.Rj]
  induction k with
  | zero =>
    intro _
    refine ⟨⟨fun a => ⟨hI.ok a, ?_⟩, fun a => a.elim, fun i hi => absurd hi (Nat.not_lt_zero _), hI.B⟩, hm⟩
    have hs := hI.size a
    have m1 : (1 : ℝ) ≤ (F₀.lab a).m := by exact_mod_cast (hI.ok a).m1
    have d0 := diam_nonneg (F₀.lab a).S
    have c0 : (0 : ℝ) ≤ (F₀.lab a).S.card := Nat.cast_nonneg _
    haveI := hI.flag a
    show C10 c R₀ 0 (F₀.lab a)
    unfold C10; rw [e0]
    have hCr : Cr * (F₀.lab a).m ≤ 1 / 200 * R₀ * (F₀.lab a).m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hR3 : R₀ ≤ R₀ ^ 3 := by nlinarith [mul_self_nonneg (R₀ - 1)]
    refine ⟨(hI.ok a).m1, ?_, ?_, ?_, fun i => isEmptyElim i⟩
    · rw [pow_zero, div_one]; linarith
    · rw [pow_zero, div_one]; nlinarith
    · rw [show (F₀.lab a).fsum = 0 by unfold Label.fsum; simp]; positivity
  | succ k ih =>
    intro hk'
    obtain ⟨p, pm⟩ := ih (by omega)
    have pk : 200 * c.Rj R₀ k ≤ P.per := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hper
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hϱ (by omega)) (by linarith)
    have st : Start2 ok agree c R₀ k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 := ⟨pk, hl k (by omega), p.lab, pm, p.pot, p.c17, p.B⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := h10 R₀ r5 P Ki Kt g agree hM ok hk k _ _ st
    have g6 := h6 R₀ r3 P g hM.bgeo.tri hM.bgeo.symm hM.bgeo.ball hM.geo.ball_card k (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 (c.eps R₀ k) fun a => (p.lab a).2
    refine ⟨⟨fun a => ⟨b3 a, g6 a⟩, b2, b1, fun z T hT => (b4 z T hT).trans b5⟩, ok_new hk _ _ _ _ _ _ _ pm fun a ha => ?_⟩
    have Rk : R₀ ≤ c.Rj R₀ k := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hϱ)
    have hd := (p.lab a).2.2.1
    have h2 : ((stage c R₀ F₀ k).2.lab a).m / (2:ℝ) ^ k ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; have : ((stage c R₀ F₀ k).2.lab a).m < 2 * 2 ^ k := ha
      exact_mod_cast this.le
    refine (hM.geo.bary _ _ (p.lab a).1.conn Rk pk (hd.trans ?_)).trans (hM.bgeo.mono _ _ _ (by linarith))
    nlinarith
#print axioms C_6g
#print axioms C_10_of_K
#print axioms ok_new
#print axioms pre2
end FH.PB
