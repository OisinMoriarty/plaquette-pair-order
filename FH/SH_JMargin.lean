/-
  The support of every telescoping prism stays inside the parent under the common translation margin.
-/
import FH.SH_JAnchor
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

namespace Patch
variable {i j l : ℕ}

theorem offsets (hi : i < n) (hj : j < B.along + 2*n) (hk : l < B.tall + 2*n) :
    let z := rot B.dir (at3 i j l)
    0 ≤ z.1 ∧ z.1 ≤ B.w + 2*(n:ℤ) ∧
    0 ≤ z.2.1 ∧ z.2.1 ≤ B.h + 2*(n:ℤ) ∧
    0 ≤ z.2.2 ∧ z.2.2 ≤ (⌊B.dt⌋₊:ℤ) + 2*(n:ℤ) := by
  rw [at3_eq]
  have ho : B.dir = 0 ∨ B.dir = 1 ∨ B.dir = 2 := by omega
  rcases ho with h|h|h <;> simp [along,tall,rot,h,Fin.ext_iff] at hj hk ⊢ <;> omega

theorem interior (h : Exact Q) (hd : 0 ≤ B.dt) (hu : 22 + 2*(n:ℝ) ≤ ξ*Q.s)
    (hs : B.Inside V Q.s (ξ*Q.s)) (hi : i < n) (hj : j < B.along + 2*n)
    (hk : l < B.tall + 2*n) :
    Interior Q (rot B.dir (B.index V + at3 i j l)) := by
  obtain ⟨u,v,w,x,y,z⟩ := offsets hi hj hk
  obtain ⟨x₁,x₂,y₁,y₂,t₁,t₂⟩ := hs
  have ha := Int.floor_le (V.t0+B.t)
  have hb := Int.lt_floor_add_one (V.t0+B.t)
  have hc := Nat.floor_le hd
  let e := rot B.dir (at3 i j l)
  have he : (0:ℝ) ≤ e.1 ∧ (e.1:ℝ) ≤ B.w + 2*(n:ℝ) ∧
      (0:ℝ) ≤ e.2.1 ∧ (e.2.1:ℝ) ≤ B.h + 2*(n:ℝ) ∧
      (0:ℝ) ≤ e.2.2 ∧ (e.2.2:ℝ) ≤ ⌊B.dt⌋₊ + 2*(n:ℝ) := by
    exact_mod_cast And.intro u (And.intro v (And.intro w (And.intro x (And.intro y z))))
  rw [index,rot_add,rot_rot]
  change Interior Q (B.origin V+e)
  constructor
  all_goals
    simp only [origin,Prod.fst_add,Prod.snd_add,h.x,h.y,zero_add,Box.t1,h.t,h.s3,
      Int.cast_add]
  · exact_mod_cast (show (20:ℝ) ≤ V.x1+B.x+e.1 by linarith)
  · exact_mod_cast (show (V.x1:ℝ)+B.x+e.1+20 ≤ Q.L1 by rw [h.s1];linarith)
  · exact_mod_cast (show (20:ℝ) ≤ V.x2+B.y+e.2.1 by linarith)
  · exact_mod_cast (show (V.x2:ℝ)+B.y+e.2.1+20 ≤ Q.L2 by rw [h.s2];linarith)
  · linarith
  · linarith

theorem margin (h : Exact Q) (hd : 0 ≤ B.dt) (hu : 22 + 2*(n:ℝ) ≤ ξ*Q.s) :
    Margin Q (B.basis Q ξ) B.dir n B.along B.tall := by
  classical
  intro p hp i hi j hj k hk
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨V,hV,rfl⟩ := (Finset.mem_filter.mp hz).2
  exact interior h hd hu hV hi hj hk
end Patch

#print axioms Patch.margin
end FH.QG.SH.Avg
