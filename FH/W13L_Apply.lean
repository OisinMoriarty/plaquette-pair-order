/-
FH.W13L_Apply. Use of the localized bound: from ONE bound on the joint jet of all readouts to `Local3`, `Local4` and the
comparison clause of `Interface.H7`, for each readout separately, with the same η (no factor for the number of bins).
`JTie` collects the instances of the INPUT identity `Junction.JetExact` that are used.
-/
import FH.W13L_StagesT
import FH.W13L_Pull
import FH.W13_Junction
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.L.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical FH.W13.Phys FH.V84Z FH.Q84.Need FH.W13.Slot
attribute [local instance] Wt.loc

variable {D : Local} {b : SBas D} {ε μ : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {U T E : Type} [Fintype U] [Nonempty U] [Fintype T] [Fintype E]
  {c : Cst} {A R₀ : ℝ} {r : Readout J (U × T)} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
  {h : ℕ → ℝ} {N : ℕ}

/-! ### one readout of the joint jets -/
local notation "pk" u => Jet.pull (put_inj (U := U) (T := T) (X := Pl d) (E := E) u)

theorem pick_pull (u : U) (X : Jet (Coord (U × T) (Pl d) E)) : Jet.pick u X = (pk u) X := rfl

theorem pull_path {ι : Type*} [Fintype ι] (u : U) (z : ℂ) (f : U × T → Pl d → ℂ) (a : ι → ℂ) (g : ι → E → ℂ) :
    (pk u) (pathJ z f a g 0) = pathJ z (fun t => f (u,t)) a g 0 := by
  have ex : exposure f ∘ put u = exposure (E := E) fun t => f (u,t) := by funext x; rcases x with ⟨t,x⟩ | e <;> rfl
  have ev : ∀ g : E → ℂ, eventOnly (T := U × T) (X := Pl d) g ∘ put u = eventOnly g := by
    intro g; funext x; rcases x with ⟨t,x⟩ | e <;> rfl
  unfold pathJ eventJ FH.C86Z.weight
  simp only [map_mul, map_prod, map_add, pull_base, pull_exp, pull_linear, ex, ev, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

theorem pull_potN (u : U) (γ : HB d J) (G) :
    (pk u) ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ G) =
      (Interface.potN b ε P hor d J c R₀ (slice r u) ρ τ N).on Finset.univ γ G := by
  refine Nat'.PN.on ?_ _ _ _
  refine (Nat'.stageN (h := put_inj u) (W := inside P hor d J r ρ 0) (W' := inside P hor d J (slice r u) ρ 0)
    (H₀ := primaryJ b ε P hor d J c.κ r τ 0) (H₀' := primaryJ b ε P hor d J c.κ (slice r u) τ 0) (fun Q ω => ?_) (fun a ω G θ s => ?_) c R₀ N).1
  · exact pull_path u _ _ _ _
  · exact pull_path u _ _ _ _

theorem pull_eff (u : U) : (pk u) (Interface.effJ b ε P hor d J c R₀ r ρ τ N) = Interface.effJ b ε P hor d J c R₀ (slice r u) ρ τ N := by
  unfold Interface.effJ
  rw [pull_int]
  congr 1; funext γ
  rw [map_mul, pull_exp, pull_potN]
  congr 1
  exact pull_path u _ _ _ _

theorem pull_zex (u : U) (w : U × T → ℝ) (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) :
    (pk u) (zex (model D ε μ d J w O)) = zex (model D ε μ d J (fun t => w (u,t)) O) := by
  funext v
  show zex (model D ε μ d J w O) (pushS (put u) v) = _
  unfold zex
  have e1 : ∀ i x, (model D ε μ d J w O).op (pushS (put u) v i) x = (model D ε μ d J (fun t => w (u,t)) O).op (v i) x := by
    intro i x; unfold pushS; rcases v i with _ | (⟨t,y⟩ | e) <;> rfl
  have e2 : ∀ i x, (model D ε μ d J w O).tm (pushS (put u) v i) x = (model D ε μ d J (fun t => w (u,t)) O).tm (v i) x := by
    intro i x; unfold pushS; rcases v i with _ | (⟨t,y⟩ | e) <;> rfl
  have e3 : ∀ i, (model D ε μ d J w O).ms (pushS (put u) v i) = (model D ε μ d J (fun t => w (u,t)) O).ms (v i) := by
    intro i; unfold pushS; rcases v i with _ | (⟨t,y⟩ | e) <;> rfl
  simp only [e1, e2, e3]
  rfl

/-- the difference for one readout is the restriction of the joint difference -/
theorem pick_diff (u : U) (w : U × T → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ J)
    (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) :
    Jet.pick u (zex (model D ε μ d J w O) - Interface.effJ b ε P hor d J c R₀ (Readout.sample w hw) ρ τ N) =
      zex (model D ε μ d J (fun t => w (u,t)) O) -
        Interface.effJ b ε P hor d J c R₀ (Readout.sample (fun t => w (u,t)) fun t => hw (u,t)) ρ τ N := by
  rw [pick_pull, map_sub, pull_zex, pull_eff]; rfl

/-! ### the three uses -/
variable (b ε μ P hor d J c R₀ ρ τ) in
/-- the joint bound for one family, all readouts sampled at given times -/
def Joint (N : ℕ) (η : ℝ) (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ)
    (U T : Type) [Fintype U] [Nonempty U] [Fintype T] : Prop :=
  ∀ (w : U × T → ℝ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ J),
    (zex (model D ε μ d J w O) - Interface.effJ b ε P hor d J c R₀ (Readout.sample w hw) ρ τ N).nm ≤
      η * Interface.Zeff b ε P hor d J c R₀ N

theorem sharp_of {η : ℝ} {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} (j : Joint b ε μ hor P d J c R₀ ρ τ N η O Unit T)
    (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) :
    (zex (model D ε μ d J u O) - Interface.effJ b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).mass ≤
      η * Interface.Zeff b ε P hor d J c R₀ N := by
  have k := j (fun t => u t.2) fun t => hu t.2
  refine le_trans ?_ k
  have m := mass_pick () (zex (model D ε μ d J (fun t : Unit × T => u t.2) O) -
    Interface.effJ b ε P hor d J c R₀ (Readout.sample (fun t : Unit × T => u t.2) fun t => hu t.2) ρ τ N)
  rw [pick_diff] at m
  exact m

/-- the bin of an event pattern in slot 0 -/
def bin0 {m : ℕ} (k₀ : Fin m) (p : Pat (Fin m × E)) (i : Fin 4) : Fin m := match p i with
  | some (some e) => e.1
  | _ => k₀

theorem bin_eq {m : ℕ} (k₀ k : Fin m) (e : E) (v : Slot (Coord T (Pl d) (Fin m × E))) (i : Fin 4) (hv : v i = some (.inr (k,e))) :
    bin0 k₀ (pats v) i = k := by
  unfold bin0 pats; rw [hv]

set_option maxHeartbeats 1000000 in
theorem three_of {η : ℝ} (h0 : 0 ≤ η * Interface.Zeff b ε P hor d J c R₀ N) {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ}
    (j : ∀ (m : ℕ) (I : Fin m → Set ℝ), Bins J m I → ∀ [Nonempty (Fin m)],
      Joint b ε μ hor P d J c R₀ (cutO d ρ I) (cutV b ε hor d τ I) N η (cutM d O D I) (Fin m) T) :
    Local3 b ε μ P hor d J (T := T) c R₀ ρ τ O N η := by
  intro m I hI u hu
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h0
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have k := j m I hI (fun t : Fin m × T => u t.1 t.2) fun t => hu t.1 t.2
  have e := extract (T := T) (X := Pl d) (E := Fin m × E) _ (fun k : Fin m => k) (fun k v => in3 d k v)
    (fun p => bin0 ⟨0,hm⟩ p 0) (fun k v hv => by obtain ⟨⟨e,he⟩,_⟩ := hv; exact bin_eq _ k e v 0 he) |>.trans k
  simp only [pick_diff] at e
  exact e

set_option maxHeartbeats 1000000 in
theorem four_of {η : ℝ} (h0 : 0 ≤ η * Interface.Zeff b ε P hor d J c R₀ N) {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ}
    (j : ∀ (m : ℕ) (I : Fin m → Set ℝ), Bins J m I → ∀ [Nonempty (Fin m × Fin m)],
      Joint b ε μ hor P d J c R₀ (cutO d ρ I) (cutV b ε hor d τ I) N η (cutM d O D I) (Fin m × Fin m) T) :
    Local4 b ε μ P hor d J (T := T) c R₀ ρ τ O N η := by
  intro m I hI u hu
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h0
  haveI : Nonempty (Fin m × Fin m) := ⟨(⟨0,hm⟩,⟨0,hm⟩)⟩
  have k := j m I hI (fun t : (Fin m × Fin m) × T => u t.1.1 t.1.2 t.2) fun t => hu t.1.1 t.1.2 t.2
  have e := extract (T := T) (X := Pl d) (E := Fin m × E) _ (fun k : Fin m × Fin m => k) (fun k v => in4 d k.1 k.2 v)
    (fun p => (bin0 ⟨0,hm⟩ p 0,bin0 ⟨0,hm⟩ p 2)) (fun k v hv => by
      obtain ⟨⟨e,he⟩,⟨e',he'⟩,_⟩ := hv
      exact Prod.ext (bin_eq _ k.1 e v 0 he) (bin_eq _ k.2 e' v 2 he')) |>.trans k
  simp only [pick_diff] at e
  rw [Fintype.sum_prod_type] at e
  exact e
#print axioms sharp_of
#print axioms three_of
#print axioms four_of
end FH.W13.L.Phys
