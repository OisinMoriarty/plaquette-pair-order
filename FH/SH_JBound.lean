/-
  The exact free trace estimate on a patch, with only normalized disjoint rectangular tests left to bound.
-/
import FH.SH_JTransfer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}
variable {Φ : MPot}
variable {α ε A J L : ℝ}

theorem cover_nn (R : Tr.Patch) (F : Field) (e : Sheet) (fl : FreeList) (p : Pos) :
    0 ≤ R.cover F e fl p := by
  unfold Tr.Patch.cover
  exact add_nonneg (mul_nonneg (by norm_num) (le_min (sq_nonneg _) (abs_nonneg _))) (by positivity)

theorem Patch.bound (h : FreeLaw S b Q lam) (hs : J14.Sample P₀ c S Q a b lam Ca)
    (hh : Room Q.s k cp) (hd : 64/ξ ≤ Q.s) (hξ : 0 < ξ) (hr : 1 ≤ r) (hu : r ≤ Q.s)
    (hb : B.Sized r) (x : Site)
    (hi : ∀ i : Draw Q.s k cp, ∀ θ ∈ phases, B.Inside (plot Q k cp x i θ) Q.s (ξ*Q.s))
    (hA : 0 ≤ A) (hJ : 0 ≤ J)
    (hq : Quotes h.mean (watch S.P Q lam) ((B.basis Q ξ).image (rot B.dir))
      (2*r) α ε C (A*a^2*Q.s^3) (J*Q.s^3) S.P.σ) :
    FH.J12.Cost S b Q lam (fun i θ ℓ =>
      er (hfun (B.flux S.P lam (plot Q k cp x i θ) ℓ / r^2)))
      (er ((major k cp * freePrice S.P.σ (reach ξ) C ε A J (lengthCost P₀ c Ca)) *
        (a^2 + r^(S.P.σ-1)))) := by
  obtain ⟨m,hm⟩ := choose_depth hξ hd hr hu
  let H := watch S.P Q lam
  let R := Patch.box hb hm
  let f := R.cover (field H B.dir) (fringe H B.dir R.a R.b)
  have hρ := free_pure h hs.wall
  have hm' : Margin H.Q (B.basis Q ξ) B.dir (2^m) B.along B.tall :=
    Patch.margin hs.cube hb.1 hm.room
  have h₁ := zero_lt_one.trans_le hs.size
  have h₂ : 20 ≤ ξ*Q.s := by nlinarith [(div_le_iff₀ hξ).mp hd]
  have ht : Paid h.mean (fun fl => ∑ p ∈ B.basis Q ξ, f fl p)
      (freePrice S.P.σ (reach ξ) C ε A J (lengthCost P₀ c Ca) * (a^2+r^(S.P.σ-1)) * Q.s^3) :=
    hρ.free R a hq (length_paid h hs) hA hJ (length_pos _ _ _).le (by positivity)
      (reach_pos ξ).le hm.high hr rfl hm'
  rw [mul_assoc (major k cp)]
  refine Patch.transfer h hh hs.cube h₁ hb h₂ x hi f (cover_nn _ _ _) ?_ ht
  intro V hV fl hl
  obtain ⟨a₁,a₂,b₁,b₂⟩ := Patch.residual hb V
  rw [←Patch.register hb.1]
  exact R.cover_face hρ hl hm' (by positivity) (Patch.belongs hs.cube h₂ hb.1 hV)
    a₁ a₂ b₁ b₂ (by linarith) rfl

#print axioms Patch.bound
end FH.QG.SH.Avg
