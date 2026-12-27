import FH.R22_Clips
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
theorem same_step (h : ∀ s t, point s t ∈ region W ↔ point s t ∈ region R)
    (H : Observer) (o) (fl) : H.J o W fl = H.J o R fl := by
  have f : step W (axis o) = step R (axis o) := by
    funext s t
    simp only [FH.QG.SH.MF.step,h]
  unfold Observer.J reading
  rw [f]

theorem Guard.member (v : Guard Q R δ a b) (h : panel Q j) (q : H22.Thick Q)
    (k : 3/2^j ≤ δ) (m : i ∈ boardN j) (p : bump δ a b (corner j i) ≠ 0)
    {x : Site} {t : ℝ} (u : point x t ∈ region (blocks Q j i)) :
    point x t ∈ region R := by
  have d := (H22.close_grid h m u).trans k
  rw [on_grid q,loc_site]
  exact fun o => ⟨(mem_inner.mp (v.sub p d) o).1.le,(mem_inner.mp (v.sub p d) o).2⟩

theorem Guard.step (v : Guard Q R δ a b) (h : panel Q j) (q : H22.Thick Q)
    (k : 3/2^j ≤ δ) (m : i ∈ struck Q R j) (p : bump δ a b (corner j i) ≠ 0)
    (H : Observer) (o) (fl) :
    H.J o (part Q R j i) fl = H.J o (blocks Q j i) fl := by
  apply same_step
  intro s t
  rw [clipped m]
  exact ⟨And.left,fun z => ⟨z,v.member h q k (hit_iff.mp m).1 p z⟩⟩

#print axioms Guard.step
end FH.R22
