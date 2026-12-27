/-
Weighted inventory changes telescope to a boundary term plus the observed occupation.
-/
import FH.CY_TOcc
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

def localStep (Q : Box) (J : ℕ) (v : Fin 3 → ℝ) (a : ℝ × Ac d) (x : Pl d) :=
  (lifted Q v x - v 2 * spanT Q J a.1) * deltaQ Q J a x

def cost (Q : Box) (J : ℕ) (v : Fin 3 → ℝ) (a : ℝ × Ac d) :=
  ∑ x ∈ bs Q d, localStep Q J v a x

def bottom (Q : Box) (v : Fin 3 → ℝ) (e : ExB d J) (x : Pl d) :=
  lifted Q v x * (((e.2.1 x).n:ℝ) - (e.1 x).n) + v 2 * (arcLength Q J * (e.1 x).n)

theorem InTrial.one_site (r : InTrial Q e G ω) (l : Q.len < J) (p : inS Q x)
    (v : Fin 3 → ℝ) :
    (∑ i, localStep Q J v (ω.2 i,ω.1.2.2 i) x) + v 2 * insideT Q J ω x =
      bottom Q v e x := by
  rw [bottom,r.occ l p,r.ends l p]
  unfold localStep deltaQ
  simp only [dnx_eq]
  simp_rw [sub_mul (lifted _ _ _),Finset.sum_sub_distrib]
  rw [mul_add,←Finset.mul_sum]
  simp_rw [mul_assoc (v 2),←Finset.mul_sum]
  ring

theorem InTrial.sum_sites (r : InTrial Q e G ω) (l : Q.len < J) (v : Fin 3 → ℝ) :
    (∑ i, cost Q J v (ω.2 i,ω.1.2.2 i)) +
      v 2 * ocR J ω (fun x t => inS Q x ∧ inT Q J t) =
      ∑ x ∈ bs Q d, bottom Q v e x := by
  unfold cost
  rw [Finset.sum_comm,occ_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x hx => r.one_site l (mem_bs.mp hx) v

omit [NeZero d] in
theorem acs_sum (ω : Hs d) (p : ℝ × Ac d → Bool) (f : ℝ × Ac d → ℝ) :
    (((acs ω).filter p).map f).sum =
      ∑ i, if p (ω.2 i,ω.1.2.2 i) then f (ω.2 i,ω.1.2.2 i) else 0 := by
  have t : ∀ L : List (ℝ × Ac d), ((L.filter p).map f).sum =
      (L.map fun a => if p a then f a else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih => by_cases h : p a = true <;> simp [h,ih]
  rw [t,acs,List.map_ofFn,List.sum_ofFn]
  rfl

def fence (Q : Box) (v : Fin 3 → ℝ) (e : ExB d J) : ℝ :=
  ∑ x ∈ bs Q d, bottom Q v e x - ((acs e.2.2.1).map (cost Q J v)).sum

theorem InTrial.fence (r : InTrial Q e G ω) (l : Q.len < J) (v : Fin 3 → ℝ) :
    (∑ i, if inA Q J (ω.2 i,ω.1.2.2 i) then cost Q J v (ω.2 i,ω.1.2.2 i) else 0) +
      v 2 * ocR J ω (fun x t => inS Q x ∧ inT Q J t) =
      CY.fence Q v e := by
  rw [CY.fence,←r.sum_sites l,r.acts,acs_sum,add_sub_right_comm,←Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [decide_eq_true_eq]
  split_ifs <;> simp_all only [sub_self,sub_zero]

#print axioms InTrial.fence
end FH.CY
