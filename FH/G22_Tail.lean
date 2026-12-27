import FH.G22_Step
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

theorem roots_telescope {r : ℕ → ℝ} (p : 0 ≤ K) (z : j ≤ k)
    (h : ∀ i, j ≤ i → i < k → |r i - r (i+1)| ≤ K * root i) :
    |r j - r k| ≤ 4*K*root j := by
  have a (m : ℕ) (t : j ≤ m) (q : m ≤ k) :
      |r j - r m| ≤ 4*K*(root j - root m) := by
    induction m,t using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have v := mul_le_mul_of_nonneg_left (root_gap m) p
      have w := abs_sub_le (r j) (r m) (r (m+1))
      linarith only [w,v,h m hm q,ih (by omega)]
  exact (a k z le_rfl).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (root_pos k).le) (by positivity))

def reach (c : Case) (k : ℕ) := place c.D k ∧ c.a * Real.sqrt (7*2^k) ≤ 1/2

theorem Cascade.tail {b : Vec → Vec} (h : Cascade c w fl Z) (x : w.Q.IsCube)
    (e : w.Q.s = c.D) (v : 0 < Z) (g : Nice b K) (u : reach c k) (s : j ≤ k) :
    |test c w fl j b - test c w fl k b| ≤ 4*rateK K Z * root j := by
  have t := g.pos
  have p : 0 < c.a := amp_pos _ _ (w.Q.hlen.trans_eq (x.2.2.2.trans e))
  refine roots_telescope (r:=fun i => test c w fl i b)
    (by unfold rateK;positivity) s ?_
  intro i _ y
  have a (l) (t : l ≤ k) : panel w.Q l := at_place x (by rw [e];exact u.1.mono t)
  exact step h (a i y.le) (a _ y) e g (u.1.mono y) (le_trans (by gcongr;norm_num) u.2)

#print axioms Cascade.tail
end FH.G22
