/-
The initial data for pmC come from the actual F0B label and the failed
primitive of a visible piece. No compactness or profile data are used.
-/
import FH.C86P_Finite
import FH.C86P_Micro
import FH.C86B_Vertex
import FH.R6_Re

open MeasureTheory Filter FH.C FH.PA FH.PB FH.R6 FH.HI FH.C86B
noncomputable section
namespace FH.C86P.Physical
open Cube Classical

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
    (d J : ℕ) [NeZero d] [NeZero J] (κ : ℝ) (h₂ : 2 ≤ d) (k : ℕ)
local notation "𝕄" => pmC d J P hor
local notation "𝔽" => famC (F0B b ε P hor d J κ 0)
local notation "ℍ" => micro d J P hor k

theorem unit : UnitDensity 𝕄 := (balgC P hor).wi0

theorem realStart (hD : D.Good) : RealStart 𝔽 := by
  intro Z ω G θ s
  change (if cfg b ε hor d J Z.1 θ.1 then f0 b ε P hor d J κ Z.1 ω.1 θ.1 0 else 0).im = 0
  split_ifs
  · simpa only [Complex.ofReal_zero] using f0_re hD b ε P hor d J κ Z.1 ω.1 θ.1 (fun _ => 0)
  · rfl

theorem finiteStart : FiniteMass 𝔽 := by
  haveI : Finite (𝔽).ι := Finite.of_injective
    (fun z : (𝔽).ι => (z.1 : Finset (Sl d × Fin J))) fun _ _ e => Subtype.ext e
  exact ⟨fun a => Finset.card_pos.mpr a.2.1,fun _ => inferInstance⟩

def init : Cube.Marks (HI.Site d) (Link d) 𝔽 :=
  fun a _ _ θ _ =>
    let p : C86B.Piece b ε P hor d J κ := ⟨a,θ⟩
    (cellB (C86B.extra p) k, cellC (extraC p h₂) k)

local notation "ℤ₀" => init b ε P hor d J κ h₂ k

theorem startMarked (hD : D.Good) (c : Cst) (R₀ : ℝ) :
    (Cube.run c R₀ ℍ ℤ₀ 0).Marked Link.fst Link.snd (markerRow (d := d) (J := J) k) := by
  intro a ω G θ s hn hi g u v _ _ _
  let p : C86B.Piece b ε P hor d J κ := ⟨a,θ⟩
  have hp : C86B.Visible p := by
    refine ⟨ω,G,s,0,?_⟩
    intro he
    apply hn
    exact (congrArg Complex.re he).trans rfl
  have hs : ∀ z ∈ C86B.marks p, z.src = 0 := fun z hz => not_not.mp (hi z hz)
  exact (hp.cell_defect hD h₂ hs k g u v).trans
    (congrArg Neg.neg (marker_sum (C86B.marks p) k g u v).symm)

theorem agrees (hD : D.Good) (c : Cst) (R₀ : ℝ) (j : ℕ) :
    (Cube.run c R₀ ℍ ℤ₀ j).Agrees :=
  Cube.run_agrees c R₀ ℍ ℤ₀ (unit P hor d J) (realStart b ε P hor d J κ hD) j

#print axioms unit
#print axioms realStart
#print axioms finiteStart
#print axioms startMarked
#print axioms agrees
end FH.C86P.Physical

