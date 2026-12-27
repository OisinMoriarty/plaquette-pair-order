/-
FH.E9_Prox. A supporting plane for the envelope at every point.
-/
import FH.E9_Quadratic
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

theorem sub_min (h : E1 q 1 ω) (ha : ∀ b, obj q K p a ≤ obj q K p b) :
    Sub q a ((2*K) • (p-a)) := by
  intro b
  have g : q a + dot ((2*K) • (p-a)) (b-a) - q b ≤ 0 := by
    refine closed_tangent (M:=K*sq (b-a)) ?_
    intro s hs hl
    have c := h.conv.2 (Set.mem_univ b) (Set.mem_univ a)
      hs.le (sub_nonneg.mpr hl.le) (by ring : s + (1-s) = 1)
    simp only [smul_eq_mul] at c
    have m := ha (s • b + (1-s) • a)
    have id : p - (s • b + (1-s) • a) = p-a-s • (b-a) := by
      funext i;simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    unfold obj at m
    rw [id,sq_sub (p-a),dot_smul,sq_smul] at m
    apply le_of_mul_le_mul_left _ hs
    rw [dot_smul_left]
    linarith only [c,m]
  linarith

def closeAt (q : V → ℝ) (K : ℝ) (p : V) : V :=
  if h : ∃ a, ∀ b, obj q K p a ≤ obj q K p b then h.choose else 0

def slope (q : V → ℝ) (K : ℝ) (p : V) : V := (2*K) • (p-closeAt q K p)

def objVal (q : V → ℝ) (K : ℝ) (p : V) : ℝ := obj q K p (closeAt q K p)

theorem least (h : E1 q 1 ω) (hk : 0 ≤ K) (p b : V) : objVal q K p ≤ obj q K p b := by
  rw [objVal,closeAt,dif_pos (obj_min h hk p)]
  exact (obj_min h hk p).choose_spec _

theorem prox (h : E1 q 1 ω) (hk : 0 ≤ K) (p : V) :
    Sub q (closeAt q K p) (slope q K p) := sub_min h (least h hk p)

theorem tangent (h : E1 q 1 ω) (hk : 0 ≤ K) (p : V) :
    Sub (objVal q K) p (slope q K p) := by
  intro r
  let a := closeAt q K p
  let b := closeAt q K r
  have z : q a + dot ((2*K) • (p-a)) (b-a) ≤ q b := prox h hk p b
  change q a + K*sq (p-a) + dot ((2*K) • (p-a)) (r-p) ≤ q b + K*sq (r-b)
  have pos := mul_nonneg hk (sq_nn ((r-b)-(p-a)))
  rw [sq_sub,dot_comm (r-b),dot_sub (p-a) r b] at pos
  rw [dot_smul_left,dot_sub] at z
  rw [dot_smul_left,dot_sub]
  have w : sq (p-a) = dot (p-a) p - dot (p-a) a := by rw [←dot_sub,dot_self]
  linarith only [pos,z,congrArg (K * ·) w]

#print axioms prox
#print axioms tangent
end FHE.Interior
