/-
A complete ordinary marked slab estimate. The full graph and charge
are shared by all children. No validity of the selected test as one of
the mutually disjoint paid flags is assumed.
-/
import FH.P84R_PiecePrice
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {w : World} {Q : Box} {lam : Record} {G : FHG.Graph}
    {C₂ c μ₀ : ℝ} {Fl : List FHG.Flag} {e : Option FHG.Flag}
    {L ℓ b : ℕ} {Fi : Index → List FHG.Flag} {i : Index}

def enrich (e : Option FHG.Flag) (Fi : Index → List FHG.Flag) (i : Index) :=
  if i = corners then e.toList ++ Fi i else Fi i

def bonus (P : Params) (s c : ℝ) (e : Option FHG.Flag) :=
  if e.isSome then c*s^(3-2*P.γ) else 0

def family (L ℓ : ℕ) (e : Option FHG.Flag) (Fi : Index → List FHG.Flag) :=
  flatten (pieces L ℓ) (enrich e Fi)

def boardCost (τ μ₀ : ℝ) (b : ℕ) := seam τ + 6*b*stripRate τ μ₀

structure Rates (w : World) (ℓ : ℕ) (C₂ c μ₀ : ℝ) : Prop where
  rank : K.RkM w.rk
  φ : FHGR.U.PotOkM w.P.ε₀ w.Φ
  charge : 24 ≤ w.Λ
  scale : 256 ≤ w.r₀
  big : 256 ≤ (w.P.K:ℝ)
  lattice : b₀ ∣ ℓ
  cube : Cubes w ℓ C₂ c
  stand : B.Stand μ₀ {w.P with ν := 1}

namespace Board
variable {v : Board L ℓ}

structure Chart (v : Board L ℓ) (w : World) (G : FHG.Graph) : Prop where
  slab : FHG.GraphOk v.slab G
  cube : ∀ i ∈ solid, FHGR.U.GraphOk (v.piece i) G
  charge : ∀ i, w.Λ ≤ (G.edge i).charge

structure Families (v : Board L ℓ) (w : World) (Fi : Index → List FHG.Flag)
    (e : Option FHG.Flag) : Prop where
  strip : ∀ i ∈ pieces L ℓ, i ∉ solid → Fi i = []
  cube : ∀ i ∈ solid, FHG.FlagsOk w.P w.r₀ ℓ (v.piece i) (Fi i)
  extra : ∀ F, e = some F → F.rho = 0 ∧ 256 ≤ F.r ∧ Chosen w.P ℓ (v.piece corners) F

theorem Families.regular (a : v.Families w Fi e) (r : Rates w ℓ C₂ c μ₀)
    (m : i ∈ pieces L ℓ) (F : FHG.Flag) (h : F ∈ Fi i) :
    256 ≤ F.r ∧ (v.piece i).gdeep F.x (16*F.r) := by
  by_cases b : i ∈ solid
  · have d := a.cube i b
    exact ⟨r.scale.trans (d.scale F h).1,d.inside F h⟩
  rw [a.strip i m b] at h
  simp at h

theorem Families.interior (a : v.Families w Fi e) (r : Rates w ℓ C₂ c μ₀) :
    v.Interior (enrich e Fi) := by
  intro i m F h
  by_cases z : i = corners
  · subst i
    rw [enrich,if_pos rfl,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨_,b,d⟩ := a.extra F (Option.mem_toList.mp h)
      have l : 16*F.r ≤ (ℓ:ℝ)/8 := by nlinarith [r.big,d.lo]
      exact ⟨b,fun _ t => d.depth (RiskF.spot_mono l t)⟩
    exact a.regular r m F h
  rw [enrich,if_neg z] at h
  exact a.regular r m F h

theorem child [FHGR.U.Item3] (r : Rates w ℓ C₂ c μ₀) (g : v.Chart w G)
    (a : v.Families w Fi e) (i : Index) (m : i ∈ pieces L ℓ)
    (lam : Record) (h : FHG.Unrestr (v.piece i) lam) :
    w.cell (v.piece i) lam G (enrich e Fi i) ≤ expW
      (v.charge (w.P.p*(ℓ:ℝ)^3+plainExtra ℓ w.P.σ C₂) (stripRate w.P.τ μ₀)
        (bonus w.P ℓ c e) i) := by
  by_cases b : i ∈ solid
  · have y : LocalWall w ℓ (v.piece i) lam .open_ G (Fi i) :=
      ⟨v.solid_is r.lattice b,rfl,h,trivial,g.cube i b,g.charge,a.cube i b⟩
    rw [charge,if_pos b]
    by_cases j : i = corners
    · subst i
      rw [enrich,if_pos rfl,if_pos rfl]
      cases e with
      | none =>
        rw [Option.toList_none,List.nil_append,show bonus w.P ℓ c none = 0 by rfl,sub_zero]
        exact r.cube.unpicked y (Nat.cast_nonneg _) (v.solid_vol b)
      | some F =>
        obtain ⟨z,_,d⟩ := a.extra F rfl
        exact r.cube.picked y (Nat.cast_nonneg _) (v.solid_vol b) z d
    rw [if_neg j,sub_zero,enrich,if_neg j]
    exact r.cube.unpicked y (Nat.cast_nonneg _) (v.solid_vol b)
  have j : i ≠ corners := fun e => b (e ▸ corner_mem)
  rw [charge,if_neg b,if_neg j,sub_zero,enrich,if_neg j,a.strip i m b]
  have low : ∀ e, 0 ≤ (G.edge e).charge := fun e =>
    (by norm_num : (0:ℝ) ≤ 24).trans (r.charge.trans (g.charge e))
  exact strip_bound r.stand (RiskC.weak_of (FH.T.U.potOk_iff.mp r.φ)) (v.one i) low

theorem price [FHGR.U.Item3] {v : Board L (FHGR.ellOf b L)}
    (hb : 0 < b) (r : Rates w (FHGR.ellOf b L) C₂ c μ₀) (g : v.Chart w G)
    (a : v.Families w Fi e) (h : FHG.Unrestr v.slab lam) :
    w.cell v.slab lam G (family L (FHGR.ellOf b L) e Fi) ≤ expW
      (eight w.P (side b L) C₂ - bonus w.P (side b L) c e +
        boardCost w.P.τ μ₀ b * (L:ℝ)^2) := by
  have z := v.cut r.rank r.φ g.slab h (fun i => r.charge.trans (g.charge i))
    (enrich e Fi) (a.interior r) _ (child r g a)
  rw [v.charge_sum] at z
  have t := mul_le_mul_of_nonneg_left (volume_gap hb L).1
    (stripRate_pos _ μ₀ w.P.hτ).le
  refine z.trans (expW_le ?_)
  unfold eight boardCost side
  unfold side at t
  linarith only [t]

#print axioms Families.interior
#print axioms child
#print axioms price
end Board
end FH.P84R
