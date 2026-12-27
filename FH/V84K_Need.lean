/-
V84K_Need. The local forms of H.8 and H.9 which group C of H.13 (modules Q84_*, V84*) needs for `Kernels`
(FH/V84S_Close.lean), in the localized norm `Wt.loc` of FH/W13_LocWt.lean.

STATUS: `LDom`, `LocalH8`, `LocalH9` ARE DEFINITIONS, INPUT, NOT PROVED HERE.
All are stated at the RETAINED histories `Tz` only (simple clocks, no free pin):
at rate zero lcb gives `RQ.EarlierT`, and pathwise bounds hold there. The law
lives on `Tz` (`RQ.retained`).
`LDom.dom` is proved: `LDom` implies the bound for one readout family. The converse is not claimed: it bounds one readout family at a time, so a sum over m bins,
each with its own density time, is bounded by it only with a factor m.

The bound f is chosen before the family, and the number of readouts (U) enters
neither B nor f. In text: |m| is integrated over the event times and the sup
over density times is INSIDE this integral (v27, definition of the norm).
-/
import FH.C86Q_Wire
import FH.W13L_Torus
import FH.RQ_Torus
import FH.V84S_Swap

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
noncomputable section
namespace FH.V84K
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z
open FH.W13.L.Phys (LProbes slice)

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)

/-- the retained histories at rate zero -/
abbrev Tz : Set (HB d J) := FH.RiskH.NP.General.chosen 0 d J

/-- f bounds the localized norm of the jet of the function a, for every joint
family of readouts, and satisfies the weighted sums of (H8). -/
def LDom (B : ℝ) (f : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) : Prop :=
  (∀ {U T E : Type} [Fintype U] [Nonempty U] [Fintype T] [Fintype E] (r : Readout J (U × T)) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ), LProbes b ε hor d J r ρ τ B →
      ∀ a, ∀ ω ∈ Tz d J, ∀ G, @Jet.nm _ _ (Wt.loc U T (Pl d) E) ((Interface.potN b ε P hor d J c R₀ r ρ τ N).val a ω G) ≤ f a) ∧
  ∀ (k i : ℕ) (z : RC d J) (S : Finset (Interface.scalN b ε P hor d J c R₀ N).ι),
    FH.B86T.Large (FH.B86T.jetC c.Cv k) (67+9+k) c.ν R₀ →
    (∀ a ∈ S, i ≤ (Interface.scalN b ε P hor d J c R₀ N).gen a ∧ z ∈ (Interface.scalN b ε P hor d J c R₀ N).sup a) →
    ∑ a ∈ S, (1 + (pmC d J P hor).diam ((Interface.scalN b ε P hor d J c R₀ N).sup a))^k * f a ≤
      FH.HR.dlt (FH.B86T.jetC c.Cv k) 67 c.ν c.ϱ R₀ i k

/-- **INPUT.** local (H8) -/
def LocalH8 (B : ℝ) : Prop := ∃ f, LDom b ε P hor d J c R₀ N B f

/-- S is carried by the time interval [s,t] -/
def Carried {E : Type} (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (S : Finset E) (s t : ℝ) : Prop :=
  ∀ e ∈ S, ∀ u, u ∉ Set.Icc s t → (∀ a, ρ u a e = 0) ∧ ∀ v, τ u v e = 0

/-- **INPUT.** local (H9). Its slots carry no density, so only the independence
of the number of readouts is asked in addition to `Interface.H9`. Whether
`Kernels` needs a modulus at the boundary bins is NOT settled here. -/
def LocalH9 (B Cs δ₀ : ℝ) : Prop :=
  ∀ {U T E : Type} [Fintype U] [Nonempty U] [Fintype T] [Fintype E] (r : Readout J (U × T)) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ), LProbes b ε hor d J r ρ τ B →
    ∀ (k : Fin J) (s δ : ℝ) (S : Finset E), (k:ℝ) ≤ s → 0 ≤ δ → s + δ ≤ k + 1 → Carried b ε hor d ρ τ S s (s+δ) →
      ∀ ω ∈ Tz d J, ∀ G z, Interface.oneEvent d ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on {z} ω G) S ≤
        FH.HR.varpi Cs (1/2) c.ν δ₀ R₀ δ

variable {b ε P hor d J c R₀ N}

theorem LDom.nonneg {B : ℝ} (hB : 1 ≤ B) {f} (h : LDom b ε P hor d J c R₀ N B f) (hT : (Tz d J).Nonempty) (a) : 0 ≤ f a := by
  let r : Readout J (Unit × Empty) := ⟨fun t => t.2.elim, fun t => t.2.elim, fun t => t.2.elim, fun t => t.2.elim⟩
  have hp : LProbes b ε hor d J r (fun _ _ (e : Empty) => e.elim) (fun _ _ e => e.elim) B :=
    ⟨hB, fun u => ⟨hB, fun k I a _ _ => by simp; positivity, fun _ _ _ t => t.elim, fun _ _ => by simp; linarith,
      fun _ e => e.elim, fun _ v => by simp; positivity, fun _ e => e.elim⟩⟩
  obtain ⟨ω, hω⟩ := hT
  exact (@Jet.nm_nn _ _ (Wt.loc Unit Empty (Pl d) Empty) _).trans (h.1 r _ _ hp a ω hω ∅)

/-- one readout family as a joint family with one member -/
def lift1 {T : Type} (r : Readout J T) : Readout J (Unit × T) where
  read t := r.read t.2
  congr t := r.congr t.2
  zero t := r.zero t.2
  add t := r.add t.2

/-- the one-readout bound at the retained histories -/
theorem LDom.dom {B : ℝ} {f} (h : LDom b ε P hor d J c R₀ N B f) {T E : Type} [Fintype T] [Fintype E] (r : Readout J T)
    (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (hp : Interface.Probes b ε hor d J r ρ τ B)
    (a) (ω : HB d J) (hω : ω ∈ Tz d J) (G) : ((Interface.potN b ε P hor d J c R₀ r ρ τ N).val a ω G).mass ≤ f a := by
  have h1 := h.1 (lift1 r) ρ τ ⟨hp.one, fun _ => hp⟩ a ω hω G
  refine le_trans (le_trans (le_of_eq ?_) (mass_pick () _)) h1
  have hs : FH.V84R.Sub (b := b) (ε := ε) (hor := hor) (d := d) r ρ τ (lift1 r) ρ τ (fun t => ((), t)) id :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have e := FH.V84S.Sw.re_pot (π := 1) (P := P) (c := c) (R₀ := R₀) hs N a ω G
  congr 1
  funext u
  refine (e u).symm.trans ?_
  congr 1
  funext i
  change (u i).map _ = (u i).map _
  congr 1
  funext x
  rcases x with ⟨t,x⟩ | e <;> rfl
end FH.V84K
#print axioms FH.V84K.LDom.nonneg
#print axioms FH.V84K.LDom.dom
