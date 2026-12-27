/-
Split a true up-inventory change into its recorded unit and its failed-site increment.
-/
import FH.CY_TEmpty
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

open FH.AR
variable {u : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}
  {j : Fin J} {k : Fin u.1.1} {χ : Bool}

section
variable (u)
def object (i : Fin u.1.1) := (Ysy b ε hor d).X (u.1.2.1 i).1

def unitStep (i : Fin u.1.1) (x : Sl d) : ℝ :=
  (b.prox ((u.1.2.1 i).2.2 x)).n - ((b.prox ((u.1.2.1 i).2.1 x)).n : ℝ)

def letterStep (i : Fin u.1.1) (x : Sl d) : ℝ :=
  (b.nu' ((u.1.2.1 i).2.2 x) : ℝ) - b.nu' ((u.1.2.1 i).2.1 x)

def held (i : ℕ) (x : Sl d) : ℝ := Dfl b (stk u.1.2.1 u.1.2.2 i x)

def quiet := ∀ i, (u.1.2.1 i).1.src = 0

def total (i : Fin u.1.1) := ∑ x ∈ object u i, unitStep u i x
def drift (v : Fin 3 → ℝ) (i : Fin u.1.1) := disp (s:=tor d) v (u.1.2.1 i).1
end

omit [NeZero J] in
theorem unit_change (hD : D₀.Good) (f : Valid true u)
    (i : Fin u.1.1) (x : Sl d) :
    (if x ∈ object u i then unitStep u i x else 0) =
      letterStep u i x - (held u (i+1) x - held u i x) := by
  have e : stk u.1.2.1 u.1.2.2 (i+1) x =
      if x ∈ object u i then mask (Y:=Ysy b ε hor d) ((u.1.2.1 i).2.2 x)
      else stk u.1.2.1 u.1.2.2 i x := by
    simp only [stk,dif_pos i.2]
    rfl
  unfold held letterStep
  rw [e]
  by_cases h : x ∈ object u i
  · rw [if_pos h,if_pos h,f.inp i x h]
    unfold unitStep
    rw [R6.nu_prox hD b ε hor (d:=d) ((u.1.2.1 i).2.2 x),
      R6.nu_prox hD b ε hor (d:=d) ((u.1.2.1 i).2.1 x)]
    push_cast
    ring
  rw [if_neg h,if_neg h,(f.off i x h).1,(f.off i x h).2,sub_self,sub_self,sub_self]

omit [NeZero d] [NeZero J] in
theorem no_loss (f : Valid true u) (x : Sl d) :
    ∑ i : Fin u.1.1, (held u (i+1) x - held u i x) = 0 := by
  have h := f.seam
  rw [if_pos rfl] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => held u (i+1) x - held u i x) u.1.1,
    Finset.sum_range_sub (fun i => held u i x)]
  unfold held
  rw [h]
  exact sub_self _

omit [NeZero J] in
theorem unit_total (hD : D₀.Good) (f : Valid true u) (w : Entries b ε hor d u)
    (h : quiet u) (i : Fin u.1.1) :
    total u i = -(∑ x, held u (i+1) x - ∑ x, held u i x) := by
  have z : ∑ x, letterStep u i x = 0 := by
    unfold letterStep
    rw [Finset.sum_sub_distrib]
    have a := R6.let_up hD b ε hor (s:=tor d) _ (w i)
    rw [h i,add_zero] at a
    exact sub_eq_zero.mpr (by exact_mod_cast a)
  have c := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => unit_change hD f i x)
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_sub_distrib,z,
    Finset.sum_sub_distrib,zero_sub] at c
  exact c

#print axioms unit_total
end FH.CY
