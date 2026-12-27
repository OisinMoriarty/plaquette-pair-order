/-
H.8(a). The physical stage before collapsing its hull fibres.
The source w adds an arbitrary time-dependent constant to every site,
including the failed-site correction. Law and projection are separate
so p may be a nonzero background, even in the other probe variables.
-/
import FH.C86Z_Inside
import FH.C86Z_Primary

noncomputable section
namespace FH.C86Z.Physical
open Classical MeasureTheory FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] (κ : ℝ) {T E : Type} [Fintype T] [Fintype E]
  (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ)
  (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
  (c : Cst) (R₀ : ℝ) (k : ℕ) (p : Coord T (Pl d) E → ℂ)

def torus : StateJ (Coord T (Pl d) E) (stage c R₀ (init b ε P hor d J κ) k) :=
  stageJ (inside P hor d J r ρ p) c R₀ (primaryJ b ε P hor d J κ r τ p) k

def Ready : Prop := PrefixReady (inside P hor d J r ρ p) c R₀ (primaryJ b ε P hor d J κ r τ p) k

theorem torus_proj : (torus b ε P hor d J κ r ρ τ c R₀ k 0).Proj 0 :=
  proj_stage (inside_proj P hor d J r ρ) (primary_proj b ε P hor d J κ r τ) c R₀ k

variable {b ε P hor d J κ r ρ τ c R₀ k p}

theorem torus_law (hD : D.Good) (hi : Ready b ε P hor d J κ r ρ τ c R₀ k p) (w : T → ℂ) :
    StateLaw (profiles b ε P hor d J κ r) density w
      (torus b ε P hor d J κ r ρ τ c R₀ k p)
      (torus b ε P hor d J κ r ρ τ c R₀ k (translate density p w)) :=
  stage_law (boundary hD r) (inside_law r ρ p w) (primary_law r τ p w) hi

theorem torus_fixed (hD : D.Good) (hi : Ready b ε P hor d J κ r ρ τ c R₀ k p) (w : T → ℂ)
    (pick : (stage c R₀ (init b ε P hor d J κ) k).1.ι → Prop) (γ : HB d J)
    (G : Finset (MkB d J))
    (hs : FibreReady (torus b ε P hor d J κ r ρ τ c R₀ k p).pot pick γ G) :
    Fixed density w (fibre (torus b ε P hor d J κ r ρ τ c R₀ k p).pot pick γ G)
      (fibre (torus b ε P hor d J κ r ρ τ c R₀ k (translate density p w)).pot pick γ G) :=
  (torus_law hD hi w).1.fibre hs

#print axioms torus_proj
#print axioms torus_law
#print axioms torus_fixed
end FH.C86Z.Physical
