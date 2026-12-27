/-
Extract the visible cells from an interior point. The argument includes station times.
-/
import FH.CY_Collar
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.C13 FH.HX.Cu
variable {Y : Finset Cell} {H : History} {A : FHG.Marks}
  {a : Timed} {s t : ℝ} {u : Unit1} {w v : Word} {x y : Site}
  {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres l : List Timed}

variable {d J : ℕ} [NeZero d] [NeZero J]
  {S : Finset (RC d J)} {h : HB d J} {p : Pl d} {j : ℤ}

theorem Chart.here (c : Chart S Y) (z : zone S p t) (t₀ : 0 ≤ t) (tJ : t < J) :
    ∃ x, tp d x = p ∧ (x,⌊t⌋) ∈ Y := by
  let x : Site := (p.1.val,p.2.val)
  have h : tp d x = p := tp_val p
  rw [←h] at z
  have fJ : ⌊t⌋ < J := Int.floor_lt.2 (by exact_mod_cast tJ)
  exact ⟨x,h,c.lift (collar z (close_self x) (by omega) le_rfl)
    ⟨Nat.cast_nonneg _,Int.ofNat_le.mpr p.1.isLt.le,Nat.cast_nonneg _,
      Int.ofNat_le.mpr p.2.isLt.le,Int.floor_nonneg.mpr t₀,fJ.le⟩⟩

theorem Chart.history (c : Chart S Y) (z : zone S (tp d x) t) (v : (x,⌊t⌋) ∈ Y) :
    (x,⌊t⌋-1) ∈ Y := by
  obtain ⟨a,b,e,f,i,k⟩ := c.range _ v
  dsimp only at a b e f i k
  exact c.lift (collar z (close_self x) le_rfl (by omega))
    ⟨by omega,b.le,by omega,f.le,by omega,by omega⟩

theorem Chart.site (c : Chart S Y) (z : zone S (tp d x) t) (v : (x,⌊t⌋) ∈ Y)
    (r : closeSite y x) : (y,⌊t⌋) ∈ Y := by
  obtain ⟨a,b,e,f,i,k⟩ := c.range _ v
  dsimp only at a b e f i k
  obtain ⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩⟩ := And.intro (abs_le.mp r.1) (abs_le.mp r.2)
  exact c.lift (collar z r (by omega) le_rfl) (by omega)

theorem Chart.seam (c : Chart S Y) (p : Pl d) : ¬ zone S p 0 := by
  intro q
  obtain ⟨x,_,hx⟩ := c.here q le_rfl (Nat.cast_pos.mpr (NeZero.pos _))
  have u : 1 ≤ ⌊(0:ℝ)⌋ := (c.range _ hx).2.2.2.2.1
  simp at u

theorem units_close {e : FreeEvent} {v : Unit1} (hu : u ∈ e.units) (hv : v ∈ e.units) :
    closeSite v.x u.x := by
  cases e with
  | pin x a b =>
    simp only [FreeEvent.units,List.mem_singleton] at hu hv
    rw [hu,hv]; exact close_self _
  | move x o a b i k =>
    simp [FreeEvent.units] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> cases o <;>
      simp [closeSite,nbr]

#print axioms Chart.site
end FH.CY
