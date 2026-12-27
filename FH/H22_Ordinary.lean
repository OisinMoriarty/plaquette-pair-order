import FH.H22_Jump
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

variable {f : Vec → ℝ}

theorem jump_exact (b : Subfield) (x : Site) (hor : Bool) (t : ℝ) :
    jump b x (nbr x hor) t = (if hor then b (nbr x hor) t 0 else b (nbr x hor) t 1) := by
  cases hor <;> simp [jump,nbr,upperEnd]

theorem ordinary (h : panel Q j) (p : FHE.Smooth f) (g : Nice (FHE.grad f) K)
    {ev : FreeEvent} (he : ev.ok Q.sites) (ht : t ∈ Set.Ico Q.t0 Q.t1) :
    |(if ev.isPin then 0 else B.evWork (wallProbe Q f) t ev)
       - 3*K*horizontal (display h g).val (t,ev)| ≤ K*(10/2^j) := by
  cases ev with
  | pin =>
    have hp := g.pos
    simp [FreeEvent.isPin,horizontal,BR.mvE]
    positivity
  | move x hor a b a' b' =>
    have e : a'.n = a.n - 1 ∨ a'.n = a.n + 1 := by
      have hm := he.2.2
      revert hm
      cases a <;> cases b <;> cases a' <;> cases b' <;> decide
    have u := jump_est h p g he.1 he.2.1 ht
      (by cases hor <;> simp [nbr]) (by cases hor <;> simp [nbr])
    rw [jump_exact] at u
    simp only [FreeEvent.isPin,B.evWork,B.moveEnds,horizontal,BR.mvE,anchor,
      Bool.false_eq_true,if_false]
    rcases e with e|e
    · rw [if_pos (by omega),show a.n-a'.n=1 by omega,Int.cast_one,mul_one]; exact u
    · rw [if_neg (by omega),show a.n-a'.n= -1 by omega,Int.cast_neg,Int.cast_one,mul_neg_one,
        mul_neg,←neg_sub (wallProbe Q f (nbr x hor) t),neg_sub_neg,abs_sub_comm]
      exact u

#print axioms ordinary
end FH.H22
