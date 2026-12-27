import FH.H22_Delta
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

def jump (b : Subfield) (x y : Site) (t : ℝ) :=
  let z := b (upperEnd x y) t
  ((y.1-x.1:ℤ):ℝ) * z 0 + ((y.2-x.2:ℤ):ℝ) * z 1

theorem jump_est (h : panel Q j) (p : FHE.Smooth f) (g : Nice (FHE.grad f) K)
    (hx : x ∈ Q.sites) (hy : y ∈ Q.sites) (ht : t ∈ Set.Ico Q.t0 Q.t1)
    (h₁ : |y.1-x.1| ≤ 1) (h₂ : |y.2-x.2| ≤ 1) :
    |wallProbe Q f y t - wallProbe Q f x t - 3*K*jump (display h g).val x y t|
      ≤ K*(10/2^j) := by
  have hc := upperEnd_in hx hy
  obtain ⟨Z,hz,he,ha⟩ := mvt_in p (position_mem hx ⟨ht.1,ht.2.le⟩)
    (position_mem hy ⟨ht.1,ht.2.le⟩) (C := position Q (upperEnd x y) t)
    (distance_site h (by simp only [upperEnd,abs_le] at h₁ h₂ ⊢;omega) (by simp only [upperEnd,abs_le] at h₁ h₂ ⊢;omega) _)
    (distance_site h (by simp only [upperEnd,abs_le] at h₁ h₂ ⊢;omega) (by simp only [upperEnd,abs_le] at h₁ h₂ ⊢;omega) _)
  have hv : ∀ (o : Fin 3) (v : ℝ), |v| ≤ 1 →
      |v * (Q.s / Q.L1 * FHE.grad f Z o) -
        3*K * (v * (display h g).val (upperEnd x y) t o)| ≤ K*(5/2^j) := by
    intro o v hv
    rw [mul_left_comm (3*K),←mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (slope_estimate h g hz hc ht he o)
  rw [wallProbe,wallProbe,←mul_sub,ha,slope_delta h]
  unfold jump
  dsimp only
  rw [mul_add,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add (hv 0 _ (by exact_mod_cast h₁))
    (hv 1 _ (by exact_mod_cast h₂))).trans_eq ?_)
  ring

#print axioms jump_est
end FH.H22
