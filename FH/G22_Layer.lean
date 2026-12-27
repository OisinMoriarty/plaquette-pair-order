import FH.G22_Size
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

def place (D : ℝ) (j : ℕ) := 1024*((2:ℝ)^j)^2 ≤ D

theorem at_place (h : Q.IsCube) (a : place Q.s j) : panel Q j := by
  refine ⟨h,?_,?_⟩
  · rw [countR,mul_div_cancel₀ _ (by positivity)]
  · rw [V22.room,countR,le_div_iff₀ (by positivity),mul_assoc,←sq]
    exact a

theorem place.mono (h : place D j) (u : k ≤ j) : place D k := by
  apply le_trans _ h
  gcongr
  norm_num

theorem panel.mesh (h : panel Q j) (u : panel Q (j+1)) (e : Q.s = c.D)
    (ha : c.a * Real.sqrt (7*2^j) ≤ 1/2) :
    Mesh c (7*2^j) (layer Q j) (grains Q j) := by
  have a : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have d := h.volume.1
  have r : Cut (layer Q j) (grains Q j) Q := overlay h.cut u.cut
  refine ⟨by linarith,?_,ha,layer_card h u,r.sep,?_,?_⟩
  · rw [←e]
    have p := (le_div_iff₀ (by positivity : (0:ℝ) < 2^j)).mp (Fits.size h).big
    linarith
  · intro z hz
    refine (pairs_mem.mp hz).2.right (u.small ?_ z.2)
    rw [←e,pow_succ,div_mul_eq_div_div,mul_comm (7:ℝ),div_mul_eq_div_div]
    linarith [show 0 < Q.s/2^j by positivity]
  · rw [←e]
    exact (total_vol r.sep r.sub).trans h.volume.2

#print axioms panel.mesh
end FH.G22
