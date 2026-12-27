/-
H.8(a). The proxy density of wiT in the actual glued kernel.
A free event has its probe only when all its sites lie in the base
and its time lies in the open slab. Marked units have no extra probe
here. Their entire vertex factor is read in the primary family.
-/
import FH.C86Z_Profiles

noncomputable section
namespace FH.C86Z.Physical
open Classical MeasureTheory FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13

variable {D : Local} {b : SBas D} {ε : ℝ} (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] {κ : ℝ} {T E : Type}

def ordinary (ρ : ℝ → Ac d → E → ℂ) (Q : Box) (γ : Hs d) (i : Fin γ.1.1) : E → ℂ :=
  if inA Q J (γ.2 i,γ.1.2.2 i) then
    match γ.1.2.2 i with
    | .inl a => ρ (γ.2 i) (.inl a)
    | .inr _ => 0
  else 0

variable [Fintype T] [Fintype E]
  (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (p : Coord T (Pl d) E → ℂ)

def inside : InnerJ (Coord T (Pl d) E) (pmC d J P hor) where
  wi Q γ := pathJ 1 (fun t x => r.read t (C86B.proxy Q.1 J γ.1 x))
    (fun _ => 1) (ordinary d J ρ Q.1 γ.1) p

theorem inside_proj : (inside P hor d J r ρ 0).Proj 0 := by
  intro Q γ
  rw [(balgC P hor).wi0]
  simp [inside]

variable {P hor d J}

theorem inside_law (w : T → ℂ) :
    InnerLaw (profiles b ε P hor d J κ r) density w
      (inside P hor d J r ρ p) (inside P hor d J r ρ (translate density p w)) := by
  intro Q γ
  exact path_ward 1 (fun t x => r.read t (C86B.proxy Q.1 J γ.1 x))
    (fun _ => 1) (ordinary d J ρ Q.1 γ.1) p w

#print axioms inside_proj
#print axioms inside_law
end FH.C86Z.Physical
