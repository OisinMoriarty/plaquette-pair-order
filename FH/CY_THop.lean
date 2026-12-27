/-
Every term of both nested series has the displacement of its hop list.
-/
import FH.CY_TAssign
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

def walk (v : Fin 3 → ℝ) (l : List (FH.PA.At s)) := (l.map (turn v)).sum
def pairs (l : List (FH.PA.At s × FH.PA.At s)) := l.flatMap fun p => [p.1,p.2]

theorem walk_split (v : Fin 3 → ℝ) (l : List (FH.PA.At s)) :
    walk v l = v 0 * ((l.map fun a => if a.1.1.2 = true then PA.dA s a else 0).sum:ℤ) +
      v 1 * ((l.map fun a => if a.1.1.2 = false then PA.dA s a else 0).sum:ℤ) := by
  unfold walk
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    cases k : a.1.1.2 <;> simp [turn,axis,k] <;> ring

theorem Given.coeff {A : As s} (r : ℂ) (h : Given L v x A) :
    Given L v x ((A.1,r • A.2) : As s) := fun g => (h g).coeff r

theorem nst_move (hD : D₀.Good) (l : List (FH.PA.At s))
    (k : List (FH.PA.At s × FH.PA.At s)) {T : As s} (h : Given L v x T) :
    Given L v (x + walk v l + walk v (pairs k)) (nst D₀ s T l k) := by
  have l1 : ∀ (r : List (FH.PA.At s)) (A : As s) (w : ℝ), Given L v w A →
      Given L v (w+walk v r) (r.foldl (fun B a => PA.br s (XA s a,SA D₀ s a) B) A) := by
    intro r
    induction r with
    | nil => exact fun A w p => by simpa [walk] using p
    | cons a r ih =>
      intro A w p
      have t : Given L v (turn v a) ((XA s a,SA D₀ s a) : As s) :=
        fun g => (Wh_move a g).sx hD _
      rw [show w+walk v (a::r) = turn v a+w+walk v r by simp [walk];ring]
      exact ih _ _ (t.br p)
  have l2 : ∀ (r : List (FH.PA.At s × FH.PA.At s)) (A : As s) (w : ℝ), Given L v w A →
      Given L v (w+walk v (pairs r)) (r.foldl (fun B a => PA.br s (S2h D₀ s a) B) A) := by
    intro r
    induction r with
    | nil => exact fun A w p => by simpa [walk,pairs] using p
    | cons a r ih =>
      intro A w p
      have t : Given L v (turn v a.1+turn v a.2) (S2h D₀ s a) :=
        fun g => (A2_move hD a.1 a.2 g).sx hD _
      rw [show w+walk v (pairs (a::r)) =
          turn v a.1+turn v a.2+w+walk v (pairs r) by simp [walk,pairs];ring]
      exact ih _ _ (t.br p)
  exact l2 k _ _ (l1 l _ _ h)

theorem first_move (hD : D₀.Good) (a : FH.PA.At s) (l : List (FH.PA.At s))
    (k : List (FH.PA.At s × FH.PA.At s)) :
    Given L v (walk v (a :: l ++ pairs k)) (ser1 D₀ s a l k) := by
  rw [show walk v (a :: l ++ pairs k) = turn v a + walk v l + walk v (pairs k)
    by simp [walk];ring]
  exact (nst_move hD l k (T := (XA s a, Wh D₀ s a -
    ((l.length + 1 : ℕ) : ℂ)⁻¹ • D₀.offX (XA s a) (Wh D₀ s a)))
    (fun g => (Wh_move a g).sub (((Wh_move a g).off hD _).coeff _))).coeff _

theorem second_move (hD : D₀.Good) (a : FH.PA.At s × FH.PA.At s)
    (k : List (FH.PA.At s × FH.PA.At s)) :
    Given L v (walk v (a.1 :: a.2 :: pairs k)) (ser2 D₀ s a k) := by
  rw [show walk v (a.1 :: a.2 :: pairs k) =
      turn v a.1 + turn v a.2 + walk (s:=s) v [] + walk v (pairs k)
    by simp [walk];ring]
  let A := A2h D₀ s a.1 a.2
  have h : Given L v (turn v a.1 + turn v a.2) ((A.1,D₀.offX A.1 A.2) : As s) :=
    fun g => (A2_move hD a.1 a.2 g).off hD _
  exact (nst_move hD [] k h).coeff _

#print axioms second_move
end FH.CY
