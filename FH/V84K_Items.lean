/-
V84K_Items. `Clause4` cut into twelve independent statements: one for each of the
eleven joining terms, and `ItemB` for the squares of the bare part.
Each asks: for every γ > 0, for all large m divisible by J, a number x of the
stated form with T4 m n ≤ x + γ.

STATUS: all `Item*` ARE DEFINITIONS, INPUT. Proved: `clause4_of`.
With q not local at the vertices (`LocalC`) the items with a legs are not
expected to hold; use them for `coupA` (`coupA_local`).
-/
import FH.V84K_Region

open MeasureTheory Filter Topology FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.V84K
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q FH.V84S

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E]
  (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
  (B : J86.Book d J (Lab' b ε P hor d J c R₀ N)) (U : J86.E.Shifts J)
  (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (cs : J86D.Join.Costs)
  (a : Link d → E) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)

/-- for all large m divisible by J there is x with p x and T4 m n ≤ x + γ -/
def Reach (n : Fin 11) (p : ℝ → Prop) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ᶠ m : ℕ in atTop, J ∣ m → ∃ x, p x ∧ T4 b ε P hor (J := J) c R₀ ρ τ N f o a m n ≤ x + γ

local notation "Q" => path b ε P hor d J c R₀ N q h₂
local notation "ev" => events P J c R₀ N q h₂

/-- **INPUT.** integrability of the squares, measurability of the bare sums -/
def ItemB : Prop := (∀ z, Integrable (J86S.Events.square ev f o z) (path b ε P hor d J c R₀ N q h₂).ℙ) ∧
  ∀ z, AEStronglyMeasurable (J86S.Events.bare ev f o z) (path b ε P hor d J c R₀ N q h₂).ℙ

section
variable [Countable (Lab' b ε P hor d J c R₀ N)]
/-- **INPUT.** AA R R', with the bare part -/
def Item0 : Prop := Reach f o a ρ τ (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) 0 fun x =>
  ∃ aa : Lab' b ε P hor d J c R₀ N → (Q).Ω → J86S.Index Q → J86S.Index Q → ℂ,
    (∀ α, ∀ i ∈ J86S.legs B α, ∀ j ∈ J86S.legs B α, J86S.Fixed Q f o ![i,j] (cs.linked * B.mass α) (fun ω => aa α ω i j)) ∧
    x = J86S.Events.bareTotal ev f o + (J86S.Scope.series inferInstance).mean (Q).ℙ (fun α ω => J86S.aa B α (aa α ω))
/-- **INPUT.** u{0,1,2} R' -/
def Item6 : Prop := Reach f o a ρ τ (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) 6 fun x =>
  ∃ aav : Lab' b ε P hor d J c R₀ N → (Q).Ω → J86S.Index Q → J86S.Index Q → J86.Cell d J → ℂ,
    (∀ α, ∀ i ∈ J86S.legs B α, ∀ j ∈ J86S.legs B α, ∀ y ∈ B.X α, J86S.Fixed Q f o ![j] (cs.linked * B.mass α) (fun ω => aav α ω i j y)) ∧
    x = (J86S.Scope.series inferInstance).mean (Q).ℙ (fun α ω => J86S.aav B α f (aav α ω))
/-- **INPUT.** u{0,2,3} R -/
def Item7 : Prop := Reach f o a ρ τ (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) 7 fun x =>
  ∃ aav : Lab' b ε P hor d J c R₀ N → (Q).Ω → J86S.Index Q → J86S.Index Q → J86.Cell d J → ℂ,
    (∀ α, ∀ i ∈ J86S.legs B α, ∀ j ∈ J86S.legs B α, ∀ y ∈ B.X α, J86S.Fixed Q f o ![i] (cs.linked * B.mass α) (fun ω => aav α ω i j y)) ∧
    x = (J86S.Scope.series inferInstance).mean (Q).ℙ (fun α ω => J86S.aavMirror B α f (aav α ω))
/-- **INPUT.** u{0,1,2,3} -/
def Item10 : Prop := Reach f o a ρ τ (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) 10 fun x =>
  ∃ w : Lab' b ε P hor d J c R₀ N → (Q).Ω → J86S.Index Q → J86S.Index Q → J86.Cell d J → J86.Cell d J → ℂ,
    (∀ α, ∀ i ∈ J86S.legs B α, ∀ j ∈ J86S.legs B α, ∀ y ∈ B.X α, ∀ y' ∈ B.X α,
      AEStronglyMeasurable (fun ω => w α ω i j y y') (Q).ℙ ∧ ∀ᵐ ω ∂(Q).ℙ, ‖w α ω i j y y'‖ ≤ cs.linked * B.mass α) ∧
    x = (J86S.Scope.series inferInstance).mean (Q).ℙ (fun α ω => J86S.aavv B α f (w α ω))
/-- **INPUT.** u{1,3} A A' -/
def Item1 : Prop := Reach f o a ρ τ (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) 1 fun x =>
  ∃ V : Lab' b ε P hor d J c R₀ N → J86M.VV d J → (Q).Ω → ℂ, (∀ α, J86M.VVEntry Q f B cs.primitive α (V α)) ∧ x = (∫ ω, ∑' α, J86M.vvValue Q B α (V α) ω ∂(Q).ℙ).re
/-- **INPUT.** n = 2: u{0,3} R A'; n = 3: u{1,2} A R' -/
def ItemAV (n : Fin 11) : Prop := Reach f o a ρ τ (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) n fun x =>
  ∃ V : Lab' b ε P hor d J c R₀ N → J86M.AV d J → (Q).Ω → ℂ, (∀ α, J86M.AVEntry Q f o B cs.primitive α (V α)) ∧ x = (∫ ω, ∑' α, J86M.avValue Q B α (V α) ω ∂(Q).ℙ).re
/-- **INPUT.** n = 8: u{0,1,3} A'; n = 9: u{1,2,3} A -/
def ItemAVV (n : Fin 11) : Prop := Reach f o a ρ τ (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) n fun x =>
  ∃ V : Lab' b ε P hor d J c R₀ N → J86M.AVV d J → (Q).Ω → ℂ, (∀ α, J86M.AVVEntry Q f B cs.primitive α (V α)) ∧ x = (∫ ω, ∑' α, J86M.avvValue Q f B α (V α) ω ∂(Q).ℙ).re
/-- **INPUT.** AA u{1,3} -/
def Item4 : Prop := Reach f o a ρ τ (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) 4 fun x =>
  J86D.Join.Fifth Q B U f cs fun _ => x
/-- **INPUT.** u{0,3} u{1,2} -/
def Item5 : Prop := Reach f o a ρ τ (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) 5 fun x =>
  J86D.Join.Sixth Q B U f cs fun _ => x

theorem sum11 (T : Fin 11 → ℝ) {γ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ} (t0 : T 0 ≤ x0 + γ/11) (t1 : T 1 ≤ x1 + γ/11)
    (t2 : T 2 ≤ x2 + γ/11) (t3 : T 3 ≤ x3 + γ/11) (t4 : T 4 ≤ x4 + γ/11) (t5 : T 5 ≤ x5 + γ/11) (t6 : T 6 ≤ x6 + γ/11)
    (t7 : T 7 ≤ x7 + γ/11) (t8 : T 8 ≤ x8 + γ/11) (t9 : T 9 ≤ x9 + γ/11) (t10 : T 10 ≤ x10 + γ/11) :
    ∑ n, T n ≤ ∑ n, (![x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] : Fin 11 → ℝ) n + γ := by
  have t := Finset.sum_le_sum (s := Finset.univ) (f := T)
    (g := fun n => (![x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] : Fin 11 → ℝ) n + γ / 11) fun n _ => by
      fin_cases n <;> assumption
  refine t.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  simp
  ring

set_option maxHeartbeats 2000000 in
/-- **`Clause4` from its items.** -/
theorem clause4_of (hB : ItemB (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) q h₂ f o)
    (h0 : Item0 q h₂ B f o cs a ρ τ) (h1 : Item1 q h₂ B f o cs a ρ τ)
    (h2 : ItemAV q h₂ B f o cs a ρ τ 2) (h3 : ItemAV q h₂ B f o cs a ρ τ 3) (h4 : Item4 q h₂ B U f o cs a ρ τ)
    (h5 : Item5 q h₂ B U f o cs a ρ τ) (h6 : Item6 q h₂ B f o cs a ρ τ) (h7 : Item7 q h₂ B f o cs a ρ τ)
    (h8 : ItemAVV q h₂ B f o cs a ρ τ 8) (h9 : ItemAVV q h₂ B f o cs a ρ τ 9) (h10 : Item10 q h₂ B f o cs a ρ τ) :
    Clause4 q h₂ B U f o cs a ρ τ := by
  intro γ hγ
  have g : 0 < γ / 11 := by positivity
  have hJ : ∃ᶠ m : ℕ in atTop, J ∣ m := by
    rw [Filter.frequently_atTop]
    exact fun n => ⟨J*n, Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero (NeZero.ne J)), dvd_mul_right _ _⟩
  refine (hJ.and_eventually ((h0 _ g).and ((h1 _ g).and ((h2 _ g).and ((h3 _ g).and ((h4 _ g).and ((h5 _ g).and
    ((h6 _ g).and ((h7 _ g).and ((h8 _ g).and ((h9 _ g).and (h10 _ g)))))))))))).mono ?_
  rintro m ⟨dv,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩
  obtain ⟨x0,⟨aa,v0,e0⟩,t0⟩ := k0 dv
  obtain ⟨x1,⟨V1,v1,e1⟩,t1⟩ := k1 dv
  obtain ⟨x2,⟨V2,v2,e2⟩,t2⟩ := k2 dv
  obtain ⟨x3,⟨V3,v3,e3⟩,t3⟩ := k3 dv
  obtain ⟨x4,e4,t4⟩ := k4 dv
  obtain ⟨x5,e5,t5⟩ := k5 dv
  obtain ⟨x6,⟨V6,v6,e6⟩,t6⟩ := k6 dv
  obtain ⟨x7,⟨V7,v7,e7⟩,t7⟩ := k7 dv
  obtain ⟨x8,⟨V8,v8,e8⟩,t8⟩ := k8 dv
  obtain ⟨x9,⟨V9,v9,e9⟩,t9⟩ := k9 dv
  obtain ⟨x10,⟨V10,v10,e10⟩,t10⟩ := k10 dv
  refine ⟨![x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10], ⟨FH.V84KF.events_bounded q h₂, hB.1, hB.2,
    ⟨⟨aa,V6,V7,V10⟩,⟨v0,v6,v7,v10⟩,e0,e6,e7,e10⟩,
    ⟨V1, fun j => if j then V3 else V2, fun j => if j then V9 else V8, v1, fun j => by cases j <;> assumption,
      fun j => by cases j <;> assumption, e1, e2, e3, e8, e9⟩, e4, e5⟩, ?_⟩
  exact sum11 _ t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
end
end FH.V84K
#print axioms FH.V84K.clause4_of
