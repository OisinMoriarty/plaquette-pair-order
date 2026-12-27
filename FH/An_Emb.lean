/-
FH.An_Emb. Use the embedding condition on a flag to bound the two periods, then control the rounded spatial interval.
-/
import FH.An_Inner
import FH.F_Cite4
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {d J : ℕ} {G : FHG.Graph} {Q : Box}
attribute [local irreducible] FHG.cps
set_option maxRecDepth 6000
variable {Fl : List FHG.Flag} {F : FHG.Flag} {r₀ rm : ℝ}

theorem room (h : FHG.FlagsOkT r₀ rm d J Fl) (hf : F ∈ Fl) :
    32 * F.r < d ∧ 32 * F.r < J := by
  constructor
  · by_contra! hd
    have nn : (0:ℝ) ≤ d := by positivity
    exact (Set.disjoint_left.mp (h.emb F hf (1,0,0) (by decide)))
      (a := (F.x.1 + d / 2,F.x.2.1,F.x.2.2))
      (by simp only [FHG.Q3,Set.mem_setOf_eq,abs_le]; constructor <;> repeat' first | constructor | linarith)
      (by simp only [FHG.Q3,FHG.shV,Set.mem_setOf_eq,abs_le,Int.cast_one,Int.cast_zero,zero_mul,one_mul]
          repeat' first | constructor | linarith)
  · by_contra! hj
    have nn : (0:ℝ) ≤ J := by positivity
    exact (Set.disjoint_left.mp (h.emb F hf (0,0,1) (by decide)))
      (a := (F.x.1,F.x.2.1,F.x.2.2 + J / 2))
      (by simp only [FHG.Q3,Set.mem_setOf_eq,abs_le]; repeat' first | constructor | linarith)
      (by simp only [FHG.Q3,FHG.shV,Set.mem_setOf_eq,abs_le,Int.cast_one,Int.cast_zero,zero_mul,one_mul]
          repeat' first | constructor | linarith)

theorem window_site {x z r u : ℝ} {a : ℤ} (o : ℤ) (up : Bool)
    (h : 256 ≤ r) (sz : 32*r < d) (lo : 0 ≤ x) (hi : x < d)
    (hu : u ∈ Set.Icc r (2*r)) (hv : z ∈ Set.Icc (-(1/8*u)) (1/8*u)) :
    let corner := FHG.rndR o up (x + 1/2 + z - FHG.Lof u / 2)
    corner ≤ a → a < corner + FHG.Lof u → -(d:ℤ) ≤ a ∧ a < 2*d := by
  rcases hu with ⟨hu,h2⟩
  rcases hv with ⟨hz,hz'⟩
  intro corner a1 a2
  have w : |(FHG.Lof u:ℝ) - u| ≤ 128 := FH.Lof_near (by linarith)
  have b : |(corner : ℝ) - (x + 1/2 + z - FHG.Lof u/2)| ≤ 256 := FH.rndR_near _ _ _
  have w' := abs_le.mp w
  have b' := abs_le.mp b
  have i : (corner:ℝ) ≤ a := by exact_mod_cast a1
  have j : (a:ℝ) < corner + (FHG.Lof u : ℝ) := by exact_mod_cast a2
  have p : -(d:ℝ) ≤ a := by linarith
  have q : (a:ℝ) < 2*d := by linarith
  exact ⟨by exact_mod_cast p,by exact_mod_cast q⟩

#print axioms room
#print axioms window_site
end FHG.Anchor
