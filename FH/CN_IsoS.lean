/-
FH.CN_IsoS: **all stages of Part C are natural under a local isomorphism** (`stage_iso`): if the starting families of two path models correspond on a window (FH.CN_Iso), so do the potentials `Φ^{[k]}` and the families `𝓕_k`, for every `k`. For the path models `pmC` of two tori the facts used of each model
separately are proved (`sinvC`): they are Lemma C.6 (`C_6g`) and the geometry of balls. No use of (LC_j), of C.10 or of any bound. No axioms, no `sorry`.
-/
import FH.CN_IsoL
import FH.R6_Geo
import FH.R6_Bc
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.CN
open FH.C Classical
section gen
variable {M M' : PM} {g R₁ R₂ : ℝ} (I : LocI M M' g R₁ R₂)
/-- **naturality of the stages** -/
theorem stage_iso (c : Cst) (R₀ : ℝ) {F₀ : Fam M g} {F₀' : Fam M' g} {r} (h0 : FR I F₀ F₀' r) (n : ℕ) (hR : ∀ k < n, R₁ ≤ c.Rj R₀ k ∧ c.Rj R₀ k ≤ R₂ ∧ 0 ≤ c.Rj R₀ k)
    (hv : ∀ k < n, SInv (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 (c.Rj R₀ k) (2 ^ k)) (hv' : ∀ k < n, SInv (stage c R₀ F₀' k).1 (stage c R₀ F₀' k).2 (c.Rj R₀ k) (2 ^ k)) :
    ∀ k ≤ n, ∃ ru rf, PR I (stage c R₀ F₀ k).1 (stage c R₀ F₀' k).1 ru ∧ FR I (stage c R₀ F₀ k).2 (stage c R₀ F₀' k).2 rf := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun u _ => u.elim, r, ⟨⟨fun u => u.elim, fun u => u.elim, fun u => u.elim, fun u => u.elim⟩, fun u => u.elim, fun u => u.elim⟩, h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨ru, rf, hU, hF⟩ := ih (by omega)
    obtain ⟨a1, a2, a3⟩ := hR k (by omega)
    have v := hv k (by omega); have v' := hv' k (by omega)
    exact ⟨_, _, add_PR I hU (V_PR I hU hF a1 a2 a3 v v' k), new_FR I hU hF a1 a2 a3 v v' k c.c₀ (c.eps R₀ k)⟩
end gen
section pmc
open FH.PA FH.PB FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J] {P : Params} {hor : Bool} {g : ℝ}
theorem ball_sub {b b' : ℝ × ℝ × ℝ} {ρ ρ' σ : ℝ} (h : ¬ Disjoint (Bl (d := d) (J := J) b ρ) (Bl b' ρ')) (hs : 2 * ρ + 1 + ρ' ≤ σ) : Bl (d := d) (J := J) b ρ ⊆ Bl b' σ := by
  obtain ⟨z, h1, h2⟩ := Finset.not_disjoint_iff.1 h
  intro x hx
  have h1 := (Finset.mem_filter.1 h1).2; have h2 := (Finset.mem_filter.1 h2).2; have h3 := (Finset.mem_filter.1 hx).2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  have t1 := dP_tri (d := d) (J := J) (pos x) b b'
  have t2 := dP_tri (d := d) (J := J) b (pos z) b'
  rw [dP_symm b (pos z)] at t2; linarith
/-- the supports of the potentials are balls of the earlier radii -/
theorem sup_ball (c : Cst) (R₀ : ℝ) (F₀ : Fam (pmC d J P hor) g) : ∀ k, ∀ u, ∃ i < k, ∃ b, (stage c R₀ F₀ k).1.sup u = (pmC d J P hor).B b (4 * c.Rj R₀ i) := by
  intro k
  induction k with
  | zero => exact fun u => u.elim
  | succ k ih =>
    rintro (u | u)
    · obtain ⟨i, hi, b, h⟩ := ih u; exact ⟨i, by omega, b, h⟩
    · exact ⟨k, by omega, _, rfl⟩
theorem ball_ne (P : Params) (hor : Bool) (b : ℝ × ℝ × ℝ) {ρ : ℝ} (h : 1 ≤ ρ) : (Bl (d := d) (J := J) b ρ).Nonempty := (bconnC P hor b ρ h).1
/-- footprints are not empty -/
theorem ne_stage (c : Cst) (hc : c.Ok) {R₀ : ℝ} (h1 : 1 ≤ R₀) (F₀ : Fam (pmC d J P hor) g) (h0 : ∀ a, (F₀.lab a).S.Nonempty) : ∀ k, ∀ a, ((stage c R₀ F₀ k).2.lab a).S.Nonempty := by
  have ρ1 : 1 ≤ c.ϱ := by linarith [hc.r.1]
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have Rk : 1 ≤ c.Rj R₀ k := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ ρ1)
    have bn : ∀ b, ((pmC d J P hor).B b (32 * c.Rj R₀ k)).Nonempty := fun b => ball_ne P hor b (by linarith)
    have tn : ∀ a, (tS (c.Rj R₀ k) (2 ^ k) ((stage c R₀ F₀ k).2.lab a)).Nonempty := fun a => by
      unfold tS; split_ifs
      · exact bn _
      · exact ih a
    rintro (q | a | ⟨l, a⟩)
    · obtain ⟨⟨n, p⟩, hn, hq⟩ := q
      have n0 : 0 < n := by change 2 ≤ n at hn; omega
      have : (tS (c.Rj R₀ k) (2 ^ k) (p ⟨0, n0⟩).lab).Nonempty := by rcases p ⟨0, n0⟩ with a | a <;> exact tn _
      obtain ⟨z, hz⟩ := this
      exact ⟨z, Finset.mem_biUnion.2 ⟨⟨0, n0⟩, Finset.mem_univ _, hz⟩⟩
    · exact ih a.1
    · show (if l = 0 then failed (c.Rj R₀ k) (2 ^ k) ((stage c R₀ F₀ k).2.lab a.1) else if l = 1 then trueRes (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 (c.Rj R₀ k) (2 ^ k) k (c.eps R₀ k) ((stage c R₀ F₀ k).2.lab a.1)
        else dumRes (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 (c.Rj R₀ k) (2 ^ k) k c.c₀ (c.eps R₀ k) ((stage c R₀ F₀ k).2.lab a.1)).S.Nonempty
      split_ifs <;> exact bn _
/-- **the facts on one model**, for `pmC` at every stage; `C10` for the starting family is the only input -/
theorem sinvC : ∀ c : Cst, c.Ok → 256 ≤ c.Cv → ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (d J : ℕ) [NeZero d] [NeZero J] (P : Params) (hor : Bool) (g : ℝ) (F₀ : Fam (pmC d J P hor) g), (∀ a, (F₀.lab a).S.Nonempty) → (∀ a, C10 c R₀ 0 (F₀.lab a)) →
    ∀ k, SInv (stage c R₀ F₀ k).1 (stage c R₀ F₀ k).2 (c.Rj R₀ k) (2 ^ k) := by
  intro c hc hv
  obtain ⟨a, h6⟩ := C_6g c hc
  refine ⟨max 1 a, le_max_left _ _, fun R₀ hR d J _ _ P hor g F₀ h0 h1 => ?_⟩
  have R1 : 1 ≤ R₀ := (le_max_left _ _).trans hR
  have G := bgeoC (d := d) (J := J) P hor
  have ρ4 : 26800 ≤ c.ϱ := by linarith [hc.r.1]
  have ρ1 : 1 ≤ c.ϱ := by linarith
  have C : ∀ k a, C10 c R₀ k ((stage c R₀ F₀ k).2.lab a) := fun k => by
    induction k with
    | zero => exact h1
    | succ k ih => exact h6 R₀ ((le_max_right _ _).trans hR) (pmC d J P hor) g G.tri G.symm G.ball (fun a ρ h => ball_cardC P hor hv a h) k _ _ (c.eps R₀ k) ih
  intro k
  have Rk : 1 ≤ c.Rj R₀ k := one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ ρ1)
  refine ⟨fun a ρ ρ' h => G.mono a ρ ρ' h, ne_stage c hc R1 F₀ h0 k, fun a ha => ?_, fun b u hu => ?_, fun b b' h => ball_sub h (by linarith)⟩
  · have hd := (C k a).2.1
    have h2 : ((stage c R₀ F₀ k).2.lab a).m / (2:ℝ) ^ k ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; have : ((stage c R₀ F₀ k).2.lab a).m < 2 * 2 ^ k := ha
      exact_mod_cast this.le
    have hd' : (pmC d J P hor).diam ((stage c R₀ F₀ k).2.lab a).S ≤ c.Rj R₀ k / 100 := hd.trans (by nlinarith)
    intro x hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have := baryB (d := d) (J := J) ((stage c R₀ F₀ k).2.lab a).S (D := c.Rj R₀ k / 100) ⟨x, hx⟩ (fun x hx y hy => (diam_pt (M := pmC d J P hor) hx hy).trans hd') x hx
    refine this.trans ?_; linarith
  · obtain ⟨i, hi, b', e⟩ := sup_ball c R₀ F₀ k u
    rw [e] at hu ⊢
    refine ball_sub hu ?_
    have Ri : 1 ≤ c.Rj R₀ i := one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ ρ1)
    have : c.ϱ * c.Rj R₀ i ≤ c.Rj R₀ k := by
      have e : c.ϱ * c.Rj R₀ i = R₀ * c.ϱ ^ (i + 1) := by unfold Cst.Rj; rw [pow_succ]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ρ1 hi) (by linarith)
    nlinarith
end pmc
end FH.CN
#print axioms FH.CN.stage_iso
#print axioms FH.CN.sinvC
