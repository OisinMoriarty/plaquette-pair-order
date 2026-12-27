/-
FH.CN_Sep: **the corrected local condition** `LCrS` and the separation of marks and flags.
`LCr.C12` (FH.PB_Cls) is asked for mark lists with no relation to the flags; for the path model `pmC` it then fails (FH.CN_Flag). In the proof of C.8 (l. 1168-1187) it is applied to the marks and flags of ONE label only, and there every mark
in the ball `B(x_i,16r_i)` of a flag lies in `B(x_i,r_i/20)`: the flag was created for a label with footprint in that small ball (C.10, kind 3), and the footprints of the other members of a cluster are disjoint (kind 1).
`MSep` states this, `LCrS` is `LCr` with `MSep` as additional HYPOTHESIS of (C12), so `LCr → LCrS` (`LCr.toS`); `LokS` = `Lok` and `MSep`; it is preserved by one stage (`okS_new`). The chain C.8 - C.10 for `LCrS`: FH.CN_C8, ..., FH.CN_C10. No axioms, no `sorry`.
-/
import FH.R6_Sum
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6.CN
open FH.R5
open FH FH.C FH.PB FH.BR FH.B Classical
variable {M : PM} {g : ℝ}
/-- every mark in the reserved ball of a flag lies in the inner ball `B(x_i, r_i/20)` -/
def MSep (M : PM) (G : ML M) {ι : Type} (x : ι → M.Pt) (r : ι → ℝ) : Prop := ∀ i, ∀ z ∈ G, M.mcell z ∈ M.B (x i) (16 * r i) → M.mcell z ∈ M.B (x i) (r i / 20)
/-- Exterior records read from some history and mark set.
    Arbitrary exterior data can prescribe incompatible initial and lower-face words. -/
def Realized (M : PM) (Q : M.Cb) (e : M.Ext) : Prop :=
  ∃ (ω : M.Hist) (G : ML M), M.ext Q ω G = e

/-- C12 requires separated marks and flags. The numerical C13 bound requires a realized exterior. -/
structure LCrS (M : PM) (ok : Finset M.Cell → ML M → Prop) (g R : ℝ) (U : Pot M) (r₀ K Ccl ccl Clow : ℝ) : Prop where
  C12 : ∀ Q e, R ≤ M.side Q → M.side Q ≤ 2 * R → M.adm g Q e → M.plain Q e → ∀ (G : ML M) (n : ℕ) (x : Fin n → M.Pt) (r : Fin n → ℝ), ok (M.cells Q) G →
    (∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) → (∀ i, r₀ ≤ r i ∧ r i ≤ M.side Q / K) →
    (∀ i, ∀ z ∈ M.B (x i) (16 * r i), z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q z) →
    (∀ i j, i ≠ j → Disjoint (M.B (x i) (16 * r i)) (M.B (x j) (16 * r j))) → MSep M G x r →
    ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω G).re) * ∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i)) ∂M.ker g Q G e ≤
      (∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e) * er (Real.exp (Ccl * M.kE G - ccl * ∑ i, r i ^ (3 / 2 : ℝ)))
  C13 : ∀ Q e, R ≤ M.side Q → M.side Q ≤ 2 * R → M.adm g Q e → M.plain Q e → (g = 0 → M.net Q e = 0) ∧
    (Realized M Q e → er (Real.exp (-(Clow * M.side Q ^ 3))) ≤ gPow g (M.net Q e) * ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e)
theorem toS {ok : Finset M.Cell → ML M → Prop} {R : ℝ} {U : Pot M} {r₀ K Ccl ccl Clow : ℝ} (h : LCr M ok g R U r₀ K Ccl ccl Clow) : LCrS M ok g R U r₀ K Ccl ccl Clow :=
  ⟨fun Q e a b c d G n x r o h1 h2 h3 h4 _ => h.C12 Q e a b c d G n x r o h1 h2 h3 h4, 
   fun Q e a b c d => ⟨(h.C13 Q e a b c d).1, fun _ => (h.C13 Q e a b c d).2⟩⟩
/-- the marks of `L` have the property `ok` and are separated from the flags of `L`, wherever the coefficient is not zero -/
def LokS (ok : Finset M.Cell → ML M → Prop) (L : Label M g) : Prop := Lok ok L ∧ ∀ ω G θ s y, L.f ω G θ s y ≠ 0 → MSep M (L.marks θ) L.x L.r
/-- the class of C.10 with `LCrS` and `LokS` -/
structure StartS {M : PM} {g : ℝ} (mG : MeasurableSpace (ML M)) (ok : Finset M.Cell → ML M → Prop) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (c : Cst) (R₀ : ℝ) (j : ℕ) (U : Pot M) (F : Fam M g) : Prop where
  per : 200 * c.Rj R₀ j ≤ M.per
  lc : LCrS M ok g (c.Rj R₀ j) U c.r₀ c.K c.Ccl c.ccl c.Clow
  lab : ∀ a, Ok5 mG agree c.κ (c.del R₀ j) (F.lab a) ∧ C10 c R₀ j (F.lab a)
  okm : ∀ a, LokS ok (F.lab a)
  pot : PotOkC agree c R₀ j U
  c17 : FH.C.C17 c R₀ j U
  B : BLe c F (c.lam R₀ j) 1
/-- **the separation is preserved by one stage.** `hS`: eligible footprints lie in `B(a,R/20)`; `hin`, `hres`: marks and reserved balls of old labels are in the footprints -/
theorem sep_new (U : Pot M) (F : Fam M g) (R : ℝ) (W j : ℕ) (c₀ ε' : ℝ) (hin : ∀ a θ, ∀ z ∈ (F.lab a).marks θ, M.mcell z ∈ (F.lab a).S) (hres : ∀ a i, M.B ((F.lab a).x i) (16 * (F.lab a).r i) ⊆ (F.lab a).S)
    (hS : ∀ a, Elig W (F.lab a) → (F.lab a).S ⊆ M.B (F.lab a).anchor (R / 20)) (h : ∀ a ω G θ s y, (F.lab a).f ω G θ s y ≠ 0 → MSep M ((F.lab a).marks θ) (F.lab a).x (F.lab a).r) :
    ∀ a ω G θ s y, ((newFam U F R W j c₀ ε').lab a).f ω G θ s y ≠ 0 → MSep M (((newFam U F R W j c₀ ε').lab a).marks θ) ((newFam U F R W j c₀ ε').lab a).x ((newFam U F R W j c₀ ε').lab a).r := by
  rintro (cl | a | ⟨k, a⟩)
  · obtain ⟨⟨n, p⟩, hn, hcon, hdj⟩ := cl
    intro ω G θ s y hne
    have hne' : ((n.factorial : ℂ)⁻¹) * ∏ i, ((p i).asLabel U F R W c₀).f ω G (θ i) (fun k => s ⟨i, k⟩) y ≠ 0 := hne
    have hf : ∀ i, ((p i).asLabel U F R W c₀).f ω G (θ i) (fun k => s ⟨i, k⟩) y ≠ 0 := fun i h0 => hne' (by rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero])
    rintro ⟨i, u⟩ z hz hb
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 hz
    change M.mcell z ∈ M.B (((p i).asLabel U F R W c₀).x u) (16 * ((p i).asLabel U F R W c₀).r u) at hb
    change M.mcell z ∈ M.B (((p i).asLabel U F R W c₀).x u) (((p i).asLabel U F R W c₀).r u / 20)
    have q1 : ∀ q : Particle F W, ∀ θ', ∀ z ∈ (q.asLabel U F R W c₀).marks θ', q.tru = true ∧ M.mcell z ∈ q.lab.S := by
      rintro (a | a) θ' z hz
      · exact ⟨rfl, hin a θ' z hz⟩
      · exact absurd hz (Finset.notMem_empty z)
    have q2 : ∀ q : Particle F W, ∀ u : (q.asLabel U F R W c₀).nF, q.tru = true ∧ M.B ((q.asLabel U F R W c₀).x u) (16 * (q.asLabel U F R W c₀).r u) ⊆ q.lab.S := by
      rintro (a | a) u
      · exact ⟨rfl, hres a u⟩
      · exact u.elim
    have q3 : ∀ q : Particle F W, ∀ ω G θ' s y, (q.asLabel U F R W c₀).f ω G θ' s y ≠ 0 → MSep M ((q.asLabel U F R W c₀).marks θ') (q.asLabel U F R W c₀).x (q.asLabel U F R W c₀).r := by
      rintro (a | a) ω G θ' s y h'
      · exact h a ω G θ' s y h'
      · exact fun i => i.elim
    by_cases e : i = l
    · subst e; exact q3 _ _ _ _ _ _ (hf i) u z hl hb
    · exact absurd ((q2 (p i) u).2 hb) fun h' => Finset.disjoint_left.1 (hdj i l e (q2 (p i) u).1 (q1 (p l) _ z hl).1) h' (q1 (p l) _ z hl).2
  · exact h a.1
  · have key : ∀ L' : Label M g, (L' = failed R W (F.lab a.1) ∨ L' = trueRes U F R W j ε' (F.lab a.1) ∨ L' = dumRes U F R W j c₀ ε' (F.lab a.1)) → ∀ ω G θ s y, L'.f ω G θ s y ≠ 0 → MSep M (L'.marks θ) L'.x L'.r := by
      rintro _ (rfl | rfl | rfl)
      · intro ω G θ s y _ _ z hz _
        exact hS a.1 a.2 (hin a.1 θ.1 z hz)
      · intro ω G θ s y hne
        exact h a.1 ω G θ.1 s y (left_ne_zero_of_mul hne)
      · intro ω G θ s y _ i; exact i.elim
    refine key (if k = 0 then failed R W (F.lab a.1) else if k = 1 then trueRes U F R W j ε' (F.lab a.1) else dumRes U F R W j c₀ ε' (F.lab a.1)) ?_
    split_ifs
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
end FH.R6.CN
#print axioms FH.R6.CN.sep_new
