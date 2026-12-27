import FH.H22_Positive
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

theorem Genuine.pins_le (h : Genuine rk c w fl) (z : Capped w.Q φ L) :
    |pins w fl φ| ≤ (w.h fl).M * L := by
  have g := (abs_add_le ..).trans (add_le_add (free_le h z) (src_le h.graph.toGraphOk z))
  rw [←add_mul,←Nat.cast_add] at g
  exact g

theorem Genuine.absM (h : Genuine rk c w fl) : |(w.m:ℝ)| ≤ ((w.h fl).M:ℝ) := by
  have a := h.pins_le (φ:=fixed 1) (L:=1) (fun _ _ _ _ => by simp [fixed])
  rwa [h.net,mul_one] at a

def plus (φ : Energy) (t : ℝ) : Energy := fun x y => φ x y+t

theorem pin_shift (w : Wit) (fl : FreeList) (φ : Energy) (t : ℝ) :
    pins w fl (plus φ t) = pins w fl φ + t*pins w fl (fixed 1) := by
  unfold pins
  rw [mul_add,show ∀ a b c d : ℝ, a+b+(c+d) = a+c+(b+d) by intros;ring]
  congr 1
  · rw [B.pinWork,B.pinWork,B.pinWork,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases fl.2.2 i <;> simp [FreeEvent.isPin,B.evWork,plus,fixed];ring
  · rw [dotNodes,dotNodes,dotNodes,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases a : (w.G.node i).In w.Q <;> simp [atQ,valueAt,a,plus,fixed];ring

theorem Genuine.obtain_pins (h : Genuine rk c w fl)
    (a : σ*(w.m:ℝ) = |(w.m:ℝ)|) (z : Capped w.Q (plus φ (L*σ)) L) :
    pins w fl φ ≤ L * (((w.h fl).M : ℝ)-|(w.m:ℝ)|) := by
  have b := (le_abs_self _).trans (h.pins_le z)
  rw [pin_shift,h.net,mul_assoc,a] at b
  linarith only [b]

#print axioms Genuine.obtain_pins
#print axioms Genuine.absM
end FH.H22
