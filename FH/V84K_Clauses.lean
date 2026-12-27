/-
V84K_Clauses. The concrete events and slopes for `V84S.Kernels`, and its
clauses `third` and `fourth` as separate statements for group B of H.13 (modules C86*)'s book.

STATUS: `Clause3`, `Clause4` ARE DEFINITIONS, INPUT. `kernels` is proved: they
give `Kernels`; the clause `adm` is `V84K.adm`.
-/
import FH.V84K_Adm

open MeasureTheory Filter Topology FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.V84K
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q FH.V84S

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E]

/-- (ρ,τ) carries the l slope (phase 1, nothing at a vertex) in the slots l e
and the a slope (phase i) of the couplings q in the slots a e. -/
structure Slopes2 (q : Couplings b ε hor d) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (l a : Link d → E) : Prop where
  lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)
  lv : ∀ s v e, τ s v (l e) = 0
  ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ)
  av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ))

variable (P J c R₀ N) in
/-- the ordinary moves of a history on the bond z.1 in the unit cell (k,k+1], labelled by
their number in the list; the time is relative to the cell, u is the a slope -/
def events (q : Couplings b ε hor d) (h₂ : 2 ≤ d) : J86S.Events (path b ε P hor d J c R₀ N q h₂) ℕ where
  labels z γ := (Finset.univ.filter fun i : Fin γ.1.1.1 => onLink z.1 (γ.1.1.2.2 i) ≠ 0 ∧
    ((z.2.val : ℕ) : ℝ) < γ.1.2 i ∧ γ.1.2 i ≤ ((z.2.val : ℕ) : ℝ) + 1).map Fin.valEmbedding
  time z γ n := if h : n < γ.1.1.1 then γ.1.2 ⟨n,h⟩ - ((z.2.val : ℕ) : ℝ) else 0
  u z γ n := if h : n < γ.1.1.1 then q.u (γ.1.1.2.2 ⟨n,h⟩) z.1 else 0

variable (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
  (B : J86.Book d J (Lab' b ε P hor d J c R₀ N)) (U : J86.E.Shifts J)
  (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (cs : J86D.Join.Costs)

/-- **INPUT.** Clause `third` of `Kernels`, book B, events above. -/
def Clause3 (l : Link d → E) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop :=
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  ∀ γ : ℝ, 0 < γ → ∃ᶠ m : ℕ in atTop,
    ∃ (Y : J86S.Third (path b ε P hor d J c R₀ N q h₂) (Lab' b ε P hor d J c R₀ N))
      (R : J86S.Rates (path b ε P hor d J c R₀ N q h₂) (Lab' b ε P hor d J c R₀ N)),
      Y.Valid (.series inferInstance) B B f cs.density cs.current U ∧ R.Valid B f o cs.linked ∧
      (events P J c R₀ N q h₂).A f o + R.one B (.series inferInstance) + R.two B (.series inferInstance) f +
        Y.mean (.series inferInstance) + R.four B (.series inferInstance) f ≤
        (disc3 b ε P hor (J := J) c R₀ ρ τ N f o l m).re + γ

/-- **INPUT.** Clause `fourth` of `Kernels`, same book and events. -/
def Clause4 (a : Link d → E) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ᶠ m : ℕ in atTop, ∃ X : Fin 11 → ℝ,
    J86D.Join.Parts (path b ε P hor d J c R₀ N q h₂) B U (events P J c R₀ N q h₂) f o cs X ∧
      ∑ n, T4 b ε P hor (J := J) c R₀ ρ τ N f o a m n ≤ ∑ n, X n + γ

variable (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a)

/-- **`Kernels` from the two open clauses.** -/
theorem kernels {l a : Link d → E} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    (h8 : LDom b ε P hor d J c R₀ N 8 F)
    (hp : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu) ρ τ 8)
    (hl : DenLoc b ε P hor d J c R₀ N)
    (hz : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), ZeroT b ε P hor d J c R₀ N (Readout.sample u hu) ρ τ)
    (hU : ∀ k, J86.E.Included U k k) (hA : 1 ≤ cs.density)
    (h3 : Clause3 q h₂ (book F hF) U f o cs l ρ τ) (h4 : Clause4 q h₂ (book F hF) U f o cs a ρ τ)
    (hs : Link d × Fin J → ℝ) (ht : ∀ z, 0 ≤ hs z ∧ hs z ≤ 1) :
    haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
    Kernels (J := J) (P := P) (c := c) (R₀ := R₀) (N := N) q h₂ hs ht (book F hF) U (events P J c R₀ N q h₂) f o l a cs ρ τ :=
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  ⟨fun z => adm hF h8 hp hl hz hU hA f z.1 z.2 (hs z) (ht z), h3, h4⟩

theorem nearby_self (k : Fin J) : J86.E.Included (J86.E.nearby J) k k := ⟨Equiv.refl _, by simp [J86.E.nearby], rfl⟩
end FH.V84K
#print axioms FH.V84K.kernels
#print axioms FH.V84K.nearby_self
