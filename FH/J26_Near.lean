/- Mean absolute difference between the physical flux and one n-th of
   the score in the corresponding slab. -/
import FH.J26_Test
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J26
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}


lemma Setup.near (e : Setup Q k cp o E r n)
    (s : J23.Frame P₀ c S Q a b lam C k cp U) :
    J24.Near S b Q lam k cp o E e.test n (cost U a Q.s S.P.σ n) := by
  have aux (j : ℕ) (hj : j < n) :=
    e.slide s (m:=j+1) (d:=j+1) (fun _ => by push_cast; rfl)
      (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by exact_mod_cast Nat.add_le_add_right hj.le 1)
  have cases' : E.dir = 0 ∨ E.dir = 1 ∨ E.dir = 2 := by omega
  rcases cases' with u|u|u
  · have p := e.time (by simp [u])
    rw [e.test_x u]
    refine finite_mean s.toSample _ (sx E) n e.npos ?_ ?_
    · intro V ℓ nt
      simp only [u]
      exact horizontal S.P lam p n nt
    · intro j hj
      have a := aux j hj
      rw [u,wide,u] at a
      exact a
  · have p := e.time (by simp [u])
    rw [e.test_y u]
    refine finite_mean s.toSample _ (sy E) n e.npos ?_ ?_
    · intro V ℓ nt
      simp only [u]
      exact vertical S.P lam p n nt
    · intro j hj
      have a := aux j hj
      rw [u,wide,u] at a
      exact a
  · rw [e.test_t u]
    have p : 0 < (n:ℝ) := by exact_mod_cast e.npos
    refine time_mean s.toSample u p ?_
    intro y hy
    have v := e.slide s (m:=0) (d:=1+n*y) (fun h => (h u).elim)
      (by linarith [mul_nonneg p.le hy.1])
      (by linarith [mul_le_mul_of_nonneg_left hy.2.le p.le])
    rw [u,wide,u] at v
    exact v

end FH.J26
#print axioms FH.J26.Setup.near
