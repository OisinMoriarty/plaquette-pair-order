/-
Every active original vertex and each of its periodic copies lies at a marked refined cell up to the usual half-cell margin.
-/
import FH.CY_GFlags
import FH.An_Place
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

variable [NeZero J]

open FH.PD (taR wR)
open FHG (er)

open FH.AR (Simp simp_meas)
open FHG (THist weightT skewF)
variable {Φ : FHG.MPot} {A : HB d J → ℝ≥0∞} {B : FHG.THist → ℝ≥0∞}

open FH.RiskH.Translate
open FHG (V3 cand Q3 shV)
variable {a₀ b₀ : V3} {v : Cv8} {u r : ℝ}

open FHG (Node pt shNode anchorG liftWindow)
open FHG.Anchor (Inner Copy Index keys ix label)
variable {Q : Box}

theorem close_point (hm : Live m) :
    dP d J (FHG.pt (point m)) (pos m.cell) ≤ 1/2 := by
  rw [dP_symm]
  cases m with
  | ed => contradiction
  | ps x j =>
    convert ps_near x j using 1
  | un x t a b s =>
    change dP d J (pos (MkB.un x t a b s).cell) (rawPoint x t.1) ≤ 1/2
    obtain ⟨h₁,h₂,h₃⟩ := cellR_t (J:=J) x t.2.1 t.2.2
    simp only [dP,MkB.cell,rawPoint,h₁,h₂,sub_self]
    exact max_le ((cdf_le dpos _).trans (by norm_num))
      (max_le ((cdf_le dpos _).trans (by norm_num)) ((cdf_le dpos _).trans h₃))

theorem tor_support (h : Fine G l) : Supported G (tour l) :=
  fun i => ⟨code l i,included h (in_nodes l i),
    (close_point (live h (in_nodes l i))).trans (by norm_num)⟩

theorem copy_x (d : ℕ) [NeZero d] (x : ℝ) (k : ℤ) :
    |cdf d (x + k*d - x)| ≤ 0 := by
  refine (cdf_min dpos _ k).trans ?_
  rw [show x + k*d - x - d * k = 0 by ring,abs_zero]

theorem copy_dist (a : V3) (c : Copy) : dP d J (translateV d J a c) a ≤ 0 :=
  max_le (copy_x d _ _) (max_le (copy_x d _ _) (copy_x J _ _))

omit [NeZero d] [NeZero J] in
theorem copy_point (d J : ℕ) (c : Copy) (v : FHG.Node) :
    FHG.pt (shNode d J c v) = translateV d J (FHG.pt v) c := by
  obtain ⟨a,b⟩ := FHG.Anchor.factor d J c v
  simp [FHG.pt,a,b,translateV]

def moveGraph (Γ : FHG.Graph) (d J : ℕ) (c : Copy) :=
  { Γ with node := fun i => shNode d J c (Γ.node i) }

theorem copied_support (h : Supported G Γ) (c : Copy) :
    Supported G (moveGraph Γ d J c) := by
  intro i
  obtain ⟨m,hm,hx⟩ := h i
  refine ⟨m,hm,?_⟩
  dsimp only [moveGraph]; rw [copy_point]
  exact (dP_tri _ (FHG.pt (Γ.node i)) _).trans
    ((add_le_add (copy_dist _ _) hx).trans_eq (zero_add _))

#print axioms copied_support
end FH.CY.GT
