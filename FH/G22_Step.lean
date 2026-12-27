import FH.G22_Lipschitz
import FH.G22_Root
import FH.G22_Offsets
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

variable {b : Vec → Vec}

def rateK (K Z : ℝ) := 3*K*2*Z*Real.sqrt 7

theorem fee (K Z : ℝ) (j : ℕ) :
    3 * (K*(2/(2:ℝ)^j)) * (Z*Real.sqrt (7*2^j)) = rateK K Z * root j := by
  rw [rateK,root,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 7)]
  have p : 0 < Real.sqrt (2^j) := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity)];ring

theorem step (h : Cascade c w fl Z) (a : panel w.Q j) (u : panel w.Q (j+1))
    (e : w.Q.s = c.D) (g : Nice b K) (r : place c.D (j+1))
    (y : c.a * Real.sqrt (7*2^j) ≤ 1/2) :
    |test c w fl j b - test c w fl (j+1) b| ≤ rateK K Z * root j := by
  have d := a.volume.1.trans_eq e
  have p : 0 < M22.stock c := mul_pos (amp_pos _ _ d) (pow_pos d _)
  let f (z : Ix × Ix) := b (corner j z.1) - b (corner (j+1) z.2)
  have v (z) (hz : z ∈ layer w.Q j) (o) : |f z o| ≤ K*(2/(2:ℝ)^j) := by
    obtain ⟨l,k⟩ := (pairs_mem.mp hz).1
    exact (g.lip _ (corner_mem l) _ (corner_mem k) o).trans
      (mul_le_mul_of_nonneg_left ((related a u hz).dist j) g.pos.le)
  have := g.pos
  rw [test,test,val,val,←sub_div,form_pair a u,abs_div,abs_of_pos p,div_le_iff₀ p,←fee]
  exact (form_le (by positivity) v (h j r y)).trans_eq (mul_assoc ..).symm

#print axioms step
end FH.G22
