/- Every draw gives an eligible cell for the exact lattice cube. -/
import FH.J12_Grid
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J12
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b z v : V3_D} {n k cp : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ : ℝ}


lemma Room.spatial (h : Room d k cp) (o : ℤ) (i : Fin (ns d k cp)) :
    0 ≤ (base cp o i:ℝ) ∧ (base cp o i:ℝ) ≤ floorSize d k := by
  have c : 0 < (cp:ℤ) := by exact_mod_cast h.2.1
  have c' : 0 < (cp:ℝ) := by exact_mod_cast h.2.1
  have z : 0 ≤ (o%cp:ℤ) := Int.emod_nonneg _ c.ne'
  have l : (o%cp:ℤ) < cp := Int.emod_lt_of_pos _ c
  have e : (i.val:ℝ) + 1 ≤ ns d k cp := by exact_mod_cast i.isLt
  have m := Nat.floor_le (show 0 ≤ floorSize d k / cp from
    div_nonneg (by linarith [h.width]) c'.le)
  have y := (le_div_iff₀ c').1 (e.trans m)
  unfold base
  push_cast
  have a : (0:ℝ) ≤ ((o%cp:ℤ):ℝ) := by exact_mod_cast z
  have b : ((o%cp:ℤ):ℝ) < (cp:ℝ) := by exact_mod_cast l
  exact ⟨by positivity,by linarith⟩

lemma Room.temporal (h : Room d k cp) (i : Fin (nt d k)) (t : θ ∈ phases) :
    0 ≤ θ+i.val ∧ θ+i.val ≤ floorSize d k := by
  have e : (i.val:ℝ) + 1 ≤ nt d k := by exact_mod_cast i.isLt
  exact ⟨add_nonneg t.1 (Nat.cast_nonneg _),le_trans (by linarith [t.2] : θ+i.val ≤ nt d k)
    (Nat.floor_le (by linarith [h.width]))⟩

structure Exact (Q : Box) : Prop where
  x : Q.x1 = 0
  y : Q.x2 = 0
  t : Q.t0 = 0
  s1 : (Q.L1:ℝ) = Q.s
  s2 : (Q.L2:ℝ) = Q.s
  s3 : Q.len = Q.s
  u : b₀ ∣ Q.L1
  w : b₀ ∣ Q.L2

lemma exact_Q (D : ℝ) (j : ℕ) : Exact (Qj D j) := by
  refine ⟨rfl,rfl,rfl,?_,?_,rfl,dvd_mul_right _ _,dvd_mul_right _ _⟩ <;>
    simp [Qj,cubeBox]

lemma eligible (hq : Exact Q) (h : Room Q.s k cp) (hk : 5 ≤ k) (o : Site)
    (i : Draw Q.s k cp) (t : θ ∈ phases) : Eligible Q Q.s cp o k hk θ (plot Q k cp o i θ) := by
  have v : (plot Q k cp o i θ).IsNearCube 0 := by
    refine ⟨⟨?_,?_,hq.u,hq.w⟩,?_,?_,?_⟩ <;> simp [plot,hq.s1,hq.s2,hq.s3]
  refine ⟨v,rfl,base_dvd _ _ _,base_dvd _ _ _,⟨(i.2.2.val:ℤ),by simp [plot]⟩,?_⟩
  have x := h.spatial o.1 i.1
  have y := h.spatial o.2 i.2.1
  have z := h.temporal i.2.2 t
  exact in_core h hk ⟨hq.x,hq.y,hq.t,hq.s1,hq.s2,hq.s3⟩ v rfl x.1 x.2 y.1 y.2 z.1 z.2

end FH.J12
#print axioms FH.J12.eligible
