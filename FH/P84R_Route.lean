/-
One half-open chart for every original flag. A translated flag keeps
the original test and phase law after relabelling, with premium one.
-/
import FH.P84R_Slab
import FH.P84T_Phase
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {L J k ℓ : ℕ} {ρ δ s t u r : ℝ}
    {x y : V3} {e : FHG.Flag} {A : Shift} {R : List FHG.Flag}

def turn (n : ℕ) (a x : ℝ) := -⌊(x-a)/n⌋

theorem turn_mem {n : ℕ} (h : 0 < n) (a x : ℝ) :
    a ≤ x+(turn n a x:ℝ)*n ∧ x+(turn n a x:ℝ)*n < a+n := by
  have v : 0 < (n:ℝ) := by exact_mod_cast h
  have l := (le_div_iff₀ v).mp (Int.floor_le ((x-a)/n))
  have u := (div_lt_iff₀ v).mp (Int.lt_floor_add_one ((x-a)/n))
  rw [turn,Int.cast_neg]
  constructor <;> linarith

theorem turn_small {n : ℕ} (h : 0 < n) (p : -(n:ℝ) ≤ s) (q : s ≤ (n:ℝ))
    (a : 0 ≤ t) (b : t < n) : -1 ≤ turn n s t ∧ turn n s t ≤ 1 := by
  have v : 0 < (n:ℝ) := by exact_mod_cast h
  obtain ⟨l,u⟩ := turn_mem h s t
  constructor
  · by_contra! y
    have d : (turn n s t:ℝ) ≤ -2 := by exact_mod_cast (by omega : turn n s t ≤ -2)
    linarith [mul_le_mul_of_nonneg_right d v.le]
  by_contra! y
  have d : 2 ≤ (turn n s t:ℝ) := by exact_mod_cast (by omega : 2 ≤ turn n s t)
  linarith [mul_le_mul_of_nonneg_right d v.le]

def xbase (A : Shift) := (A.1:ℝ)-1/2
def ybase (A : Shift) := (A.2.1:ℝ)-1/2

def route (L J : ℕ) (A : Shift) (δ : ℝ) (x : V3) : Shift :=
  (turn L (xbase A) x.1,turn L (ybase A) x.2.1,turn J (originTime A δ) x.2.2)

def Charted (L J : ℕ) (A : Shift) (δ : ℝ) (x : V3) : Prop :=
  (xbase A ≤ x.1 ∧ x.1 < xbase A+L) ∧
  (ybase A ≤ x.2.1 ∧ x.2.1 < ybase A+L) ∧
  originTime A δ ≤ x.2.2 ∧ x.2.2 < originTime A δ+J

def spatial (L : ℕ) (a : Shift) : Site := (a.1*L,a.2.1*L)
def clock (J : ℕ) (a : Shift) : ℤ := a.2.2*J

def reroute (L J : ℕ) (a : Shift) (e : FHG.Flag) :=
  { P84T.relocate (spatial L a) (clock J a) e with rho:=1 }

def routed (L J : ℕ) (A : Shift) (δ : ℝ) (e : FHG.Flag) :=
  reroute L J (route L J A δ e.x) e

theorem reroute_x (L J a e) :
    (reroute L J a e).x = move L J a e.x := by
  ext <;> simp [reroute,P84T.relocate,FH.RiskH.Translate.point,spatial,clock,move]

theorem routed_x (L J A δ e) :
    (routed L J A δ e).x = move L J (route L J A δ e.x) e.x :=
  reroute_x .. 

theorem routed_law (L J A δ e) :
    ∑' ph, (routed L J A δ e).law ph = ∑' ph, e.law ph :=
  P84T.law (spatial L (route L J A δ e.x)) (clock J (route L J A δ e.x)) e

theorem routed_prob (L J a e) (P H R) :
    (reroute L J a e).probR P H R = (P84T.relocate (spatial L a) (clock J a) e).probR P H R := rfl

theorem routed_mem (p : 0 < L) (j : 0 < J) (A δ e) :
    Charted L J A δ (routed L J A δ e).x := by
  rw [routed_x]
  exact ⟨turn_mem p _ _,turn_mem p _ _,turn_mem j _ _⟩

theorem shift_disjoint (w : ∀ t, Disjoint (FHG.Q3 x r) (FHG.shV L J t (FHG.Q3 y u)))
    (i j : Shift) : Disjoint (Q3 (move L J i x) r) (Q3 (move L J j y) u) := by
  refine Set.disjoint_left.mpr fun z a b => ?_
  have h := (move_box L J (-i)).mpr a
  have k := (move_box L J (-i)).mpr b
  rw [move_add,neg_add_cancel,move_zero] at h
  rw [move_add] at k
  have d := w (-i+j)
  rw [shifted_box] at d
  exact Set.disjoint_left.mp d h k

theorem route_small (p : Grid L J k s ρ) (a : OnCover L A) (d : 0 < δ) (f : δ < 1)
    (h : Dom L J x) :
    let u := route L J A δ x
    (-1 ≤ u.1 ∧ u.1 ≤ 1) ∧ (-1 ≤ u.2.1 ∧ u.2.1 ≤ 1) ∧ -1 ≤ u.2.2 ∧ u.2.2 ≤ 1 := by
  have z : 0 < L := by have := p.Lpos;omega
  have l : (L:ℝ) ≤ J := by exact_mod_cast p.jge
  have w : ∀ m : ℤ, -(L:ℤ) < m ∧ m < L → -(L:ℝ)+1 ≤ m ∧ (m:ℝ)+1 ≤ L := by
    intro m e
    exact ⟨by exact_mod_cast (by omega : -(L:ℤ)+1 ≤ m),
      by exact_mod_cast (by omega : m+1 ≤ (L:ℤ))⟩
  obtain ⟨x₀,x₁⟩ := w _ a.1
  obtain ⟨y₀,y₁⟩ := w _ a.2.1
  obtain ⟨t₀,t₁⟩ := w _ a.2.2
  exact ⟨turn_small z (by unfold xbase;linarith : -(L:ℝ) ≤ xbase A) (by unfold xbase;linarith)
    h.1 h.2.1,
    turn_small z (by unfold ybase;linarith : -(L:ℝ) ≤ ybase A) (by unfold ybase;linarith)
      h.2.2.1 h.2.2.2.1,
    turn_small p.Jpos (by unfold originTime;linarith : -(J:ℝ) ≤ originTime A δ)
      (by unfold originTime;linarith) h.2.2.2.2.1 h.2.2.2.2.2⟩

#print axioms routed_x
#print axioms routed_law
#print axioms routed_prob
#print axioms routed_mem
#print axioms shift_disjoint
#print axioms route_small
end FH.P84R
