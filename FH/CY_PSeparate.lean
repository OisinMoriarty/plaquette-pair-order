/-
No two different visible lifts have the same clock. Each coordinate uses the actual diameter bound.
-/
import FH.CY_PVisible
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FHG
variable {i k : Fin n} {p q : ℤ × ℤ × ℤ}

theorem period_clock (D : Dt d J w ts ev) {p q : ℤ}
    (e : ts i + p*J = ts k + q*J) : i = k ∧ p = q := by
  have t := D.rng i
  have s := D.rng k
  have le : ∀ a b : ℤ, a < b → (a:ℝ)*J + J ≤ b*J := by
    intro a b h
    have m : (a:ℝ)+1 ≤ b := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℝ) J)]
  rcases lt_trichotomy p q with h|rfl|h
  · linarith [le _ _ h]
  · exact ⟨D.mono.injective (add_right_cancel e),rfl⟩
  linarith [le _ _ h]

theorem period_site (hd : 2 ≤ d) {u v a b : ℤ}
    (h : |v-u| ≤ 1) (t : 4*(u+a*d-(v+b*d)).natAbs < d) : a = b := by
  have p := abs_le.mp h
  rcases lt_trichotomy a b with k|k|k
  · have m := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt k) (Int.natCast_nonneg d)
    rw [add_mul,one_mul] at m
    omega
  · exact k
  have m := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt k) (Int.natCast_nonneg d)
  rw [add_mul,one_mul] at m
  omega

theorem raw_same (hd : 2 ≤ d) (e : kap d J (tcells d J) X ≠ 0)
    (D : Dt d J w ts ev) (a : Pointed X (rawE d J ts ev p i))
    (b : Pointed X (rawE d J ts ev q k)) (t : (rawE d J ts ev p i).t = (rawE d J ts ev q k).t) :
    rawE d J ts ev p i = rawE d J ts ev q k := by
  obtain ⟨rfl,l⟩ := period_clock (i:=i) (k:=k) (p:=p.2.2) (q:=q.2.2) D t
  obtain ⟨u,hu,s,x⟩ := raw_point a
  obtain ⟨v,hv,r,y⟩ := raw_point b
  have c : cdist ((shU d p u).x,s) ((shU d q v).x,r) ≤ cdiam X :=
    le_trans (Finset.le_sup (f:=fun z => cdist ((shU d p u).x,s) z) y)
      (Finset.le_sup (f:=fun z => X.sup fun z' => cdist z z') x)
  have m := (kap_mem e).1.trans_le (min_le_left _ _)
  simp only [cdist,shU] at c
  have f := units_close hu hv
  have u₁ := period_site (a:=p.1) (b:=q.1) hd f.1 (by omega)
  have u₂ := period_site (a:=p.2.1) (b:=q.2.1) hd f.2 (by omega)
  rw [show p = q from Prod.ext u₁ (Prod.ext u₂ l)]

#print axioms raw_same
end FH.CY
