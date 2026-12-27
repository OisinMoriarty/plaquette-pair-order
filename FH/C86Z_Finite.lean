/-
H.8(a). All potential sums in a finite C stage are finite by the
finite-mass theorem of C86P. No assumptions on the tails of these
sums are needed for the physical recursion or its hull fibres.
-/
import FH.C86Z_Scalar
import FH.C86Z_Torus
import FH.C86P_Finite

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.C FH.W13
open FH.C86P.Cube (FiniteMass stage_finite)

section abstract
variable {M : PM} {F : Fam M 0} {U : Pot M} {α : Type}
  {R R₀ : ℝ} {j b k : ℕ} {y : Fld} {c : Cst}
  {W : InnerJ α M} {P : PotJ α U} {H : FamJ α F}

theorem summ_finite {ι : Type} [Finite ι] (f : ι → Jet α) : Summ f := by
  letI := Fintype.ofFinite ι
  exact fun _ => (hasSum_fintype _).summable

theorem pot_ready [Finite U.ι] (P : PotJ α U) : P.Ready :=
  fun _ _ _ => summ_finite _

variable [Fintype α]

theorem fibre_ready [Finite U.ι] (P : PotJ α U) (pick ω G) : FibreReady P pick ω G :=
  summ_finite _

theorem ScalarStep.ready (g : ScalarStep U F R b y) (hw : W.Proj y) (hu : P.Proj y)
    (hU : Finite U.ι) (hF : FiniteMass F)
    (m : StepMoments W P H R b) (j : ℕ) : StepReady W P H R b j := by
  haveI : Finite (Vpot U F R b j).ι := hF.elig b
  exact ⟨g.side, pot_ready _, fun a e => (g.trials a e).ready hw hu (m a e), pot_ready _⟩

theorem ScalarPrefix.ready (g : ScalarPrefix F c R₀ k y) (hF : FiniteMass F)
    (hw : W.Proj y) (hf : H.Proj y) (m : PrefixMoments W c R₀ H k) :
    PrefixReady W c R₀ H k := by
  intro j hj
  obtain ⟨f,u⟩ := stage_finite hF c R₀ j
  exact (g j hj).ready hw (proj_stage hw hf c R₀ j).1 u f (m j hj) j

end abstract
namespace Physical
open FH.PA FH.PB FH.R6 FH.HI FH.AR

variable {D : Local} (β : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] (κ : ℝ) {T E : Type} [Fintype T] [Fintype E]

theorem mass_init : FiniteMass (init β ε P hor d J κ) := by
  haveI : Finite (init β ε P hor d J κ).ι :=
    Finite.of_injective (fun a => (a.1 : Finset (Sl d × Fin J))) Subtype.val_injective
  exact ⟨fun a => Finset.card_pos.mpr a.2.1, fun _ => inferInstance⟩

theorem finite_pot (c : Cst) (R₀ : ℝ) (k : ℕ) :
    Finite (stage c R₀ (init β ε P hor d J κ) k).1.ι :=
  (stage_finite (mass_init β ε P hor d J κ) c R₀ k).2

variable {β ε P hor d J κ} {c : Cst} {R₀ : ℝ} {k : ℕ}
  {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ}
  {τ : ℝ → (Ysy β ε hor d).V → E → ℂ} {p : Coord T (Pl d) E → ℂ}

theorem ready_zero (g : ScalarPrefix (init β ε P hor d J κ) c R₀ k 0)
    (m : PrefixMoments (inside P hor d J r ρ 0) c R₀ (primaryJ β ε P hor d J κ r τ 0) k) :
    Ready β ε P hor d J κ r ρ τ c R₀ k 0 :=
  g.ready (mass_init β ε P hor d J κ) (inside_proj P hor d J r ρ)
    (primary_proj β ε P hor d J κ r τ) m

theorem full_fixed (hD : D.Good) (hi : Ready β ε P hor d J κ r ρ τ c R₀ k p) (w : T → ℂ)
    (pick : (stage c R₀ (init β ε P hor d J κ) k).1.ι → Prop) (γ : HB d J)
    (G : Finset (MkB d J)) :
    Fixed density w (fibre (torus β ε P hor d J κ r ρ τ c R₀ k p).pot pick γ G)
      (fibre (torus β ε P hor d J κ r ρ τ c R₀ k (translate density p w)).pot pick γ G) := by
  haveI := finite_pot β ε P hor d J κ c R₀ k
  exact torus_fixed hD hi w pick γ G (fibre_ready _ _ _ _)

end Physical

#print axioms summ_finite
#print axioms pot_ready
#print axioms fibre_ready
#print axioms ScalarStep.ready
#print axioms ScalarPrefix.ready
#print axioms Physical.mass_init
#print axioms Physical.finite_pot
#print axioms Physical.ready_zero
#print axioms Physical.full_fixed
end FH.C86Z
