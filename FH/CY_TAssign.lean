/-
Local lift of a spatial hop and preservation under the resolvent and commutator.
-/
import FH.CY_TShift
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.P FH.R6 Matrix
open scoped Matrix
variable {D₀ : Local} {s : FHG.Shape} {X Y : Finset s.V}
  {A B : M1 s} {U V : M2 s} {L : s.V → ℝ} {x y z : ℝ}
  {v : Fin 3 → ℝ}

def axis (v : Fin 3 → ℝ) (o : Bool) := if o then v 0 else v 1
def turn (v : Fin 3 → ℝ) (a : FH.PA.At s) := axis v a.1.1.2 * PA.dA s a

def Gate (s : FHG.Shape) (L : s.V → ℝ) (v : Fin 3 → ℝ) (X : Finset s.V) :=
  ∀ e : Bd s, bfs e ∈ X → bsn e ∈ X → L (bsn e) - L (bfs e) = axis v e.1.2

theorem Gate.sub (h : Gate s L v Y) (k : X ⊆ Y) : Gate s L v X :=
  fun e a b => h e (k a) (k b)

def Given (L : s.V → ℝ) (v : Fin 3 → ℝ) (x : ℝ) (A : As s) :=
  Gate s L v A.1 → Shift (moment (s:=s) L) x A.2

theorem Given.br {A B : As s} (p : Given L v x A) (q : Given L v y B) :
    Given L v (x+y) (PA.br s A B) := by
  intro h
  have a := p (h.sub Finset.subset_union_left)
  have b := q (h.sub Finset.subset_union_right)
  unfold PA.br
  dsimp only
  split_ifs
  · exact .zero
  exact (a.mul b).sub (by rw [add_comm];exact b.mul a)

theorem Wh_move (a : FH.PA.At s) (h : Gate s L v (XA s a)) :
    Shift (moment (s:=s) L) (turn v a) (Wh D₀ s a) := by
  have w := h a.1 (by simp [XA]) (by simp [XA])
  unfold Wh
  refine Shift.neg (Shift.sum _ fun i => Shift.sum _ fun j => Shift.coeff _ ?_)
  dsimp only
  have p : Shift (moment (s:=s) L) (if a.2.1 then -(axis v a.1.1.2) else 0)
      ((cOp (ord s) (bfs a.1) (i,a.2.1))ᴴ * cOp (ord s) (bsn a.1) (j,a.2.1)) := by
    intro b c q
    have e : ∀ z, (nup (b z):ℝ) - nup (c z) =
        (if z = bfs a.1 ∧ a.2.1 = true then 1 else 0) -
         if z = bsn a.1 ∧ a.2.1 = true then 1 else 0 := by
      intro z
      exact_mod_cast R6.hop_site q z
    unfold moment
    rw [← Finset.sum_sub_distrib]
    simp_rw [←mul_sub,e]
    cases a.2.1 <;> simp [mul_sub,Finset.sum_sub_distrib]
    linarith
  split_ifs with e
  · convert p using 1
    cases k : a.2.1 <;> simp [turn,PA.dA,e,k]
  convert p.star using 1
  cases k : a.2.1 <;> simp [turn,PA.dA,e,k]

theorem Shift.off (hD : D₀.Good) (X : Finset s.V)
    (k : Shift (moment (s:=s) L) x A) :
    Shift (moment (s:=s) L) x (D₀.offX X A) :=
  ((k.left (site (s:=s) (PX_sc hD X))).right (site (s:=s) (QX_sc hD X))).add
    ((k.left (site (s:=s) (QX_sc hD X))).right (site (s:=s) (PX_sc hD X)))

theorem Shift.sx (hD : D₀.Good) (X : Finset s.V)
    (k : Shift (moment (s:=s) L) x A) :
    Shift (moment (s:=s) L) x (D₀.SX (ord s) X A) :=
  ((k.left (site (s:=s) (RX_sc _ X))).right (site (s:=s) (PX_sc hD X))).sub
    ((k.left (site (s:=s) (PX_sc hD X))).right (site (s:=s) (RX_sc _ X)))

theorem A2_move (hD : D₀.Good) (a b : FH.PA.At s) :
    Given L v (turn v a + turn v b) (A2h D₀ s a b) := by
  apply Given.br
  · exact fun g => (Wh_move a g).sx hD _
  · exact fun g => (Wh_move b g).sub (((Wh_move b g).off hD _).coeff _)

#print axioms A2_move
end FH.CY
