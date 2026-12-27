import FH.H22_FacePos
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

variable {T : Tile} {f : Vec → ℝ}

structure Sloped (f : Vec → ℝ) (K : ℝ) : Prop where
  cont : Continuous f
  pos : 0 < K
  bound : ∀ x ∈ zone, ∀ y ∈ zone, |f x-f y| ≤ K*dist x y

theorem sloped (g : FHE.Smooth f) : ∃ K, Sloped f K := by
  obtain ⟨M,m⟩ := (isCompact_Icc (a:=(0:Vec)) (b:=1)).exists_bound_of_continuousOn
    (g.continuous_fderiv (by simp)).continuousOn
  have h : LipschitzOnWith (Real.toNNReal M) f (Set.Icc 0 1) :=
    (convex_Icc (0:Vec) 1).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (g.differentiable (by simp)) x)
      (fun x hx => by rw [←NNReal.coe_le_coe,coe_nnnorm];exact (m x hx).trans (Real.le_coe_toNNReal M))
  refine ⟨(Real.toNNReal M:ℝ)+1,g.continuous,by positivity,?_⟩
  intro x hx y hy
  rw [←Real.dist_eq]
  exact (h.dist_le_mul x hx y hy).trans (by gcongr;linarith)

theorem Sloped.near (g : Sloped f K) (h : Thick Q) (hx : x ∈ Q.sites)
    (ht : t ∈ Set.Icc Q.t0 Q.t1) (hd : faceDepth Q T.f x t ≤ 8)
    (a : faceFoot T.f x t ∈ T.region Q) (m : T ∈ tilesAt j) :
    |f (position Q x t) - tmean_D f T| ≤ K*(gap Q.s j / Q.s) := by
  have q := FHE.mem_ta.mp m
  have q1 := q.1;subst j;let P := FHE.ut T q.2
  have e : FHE.tl P = T := FHE.tl_ut _ _
  rw [abs_sub_comm,←e,FHE.tmean_eq]
  apply FHE.tme_close g.cont
  intro y hy
  have r : (y 0,y 1) ∈ unitSq T := by
    rw [←e]
    exact ⟨hy 0,hy 1⟩
  have b := h.foot hx ht hd a q.2.1 q.2.2 r
  rw [show T.f = FHE.fc P.1 by exact (congrArg Tile.f e).symm,FHE.femb] at b
  rw [abs_sub_comm]
  exact (g.bound _ (position_mem hx ht) _ (FHE.fpt_Icc _ (FHE.tile_sub P hy))).trans
    (mul_le_mul_of_nonneg_left b g.pos.le)

#print axioms sloped
#print axioms Sloped.near
end FH.H22
