/-
The inherited actions of the outer box are pinned to the outside rim. A cell that touches the core never carries one of these actions.
-/
import FH.C8_Line
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good good_half)
variable {Pal : Palette} {l : Face → ℝ}

def Rim (n : ℕ) (u : N3) (f : Face) : Prop :=
  if QG.SH.B.pos f then u (axis f)+1=n else u (axis f)=0

theorem Mid.no_rim (h : Mid k u) (f : Face) : ¬ Rim (2^k) u f := by
  have := h (axis f)
  unfold Rim;split <;> omega

namespace Fit
variable (g : Fit c Q V k)
local notation "Wo" => (cell Q V k u)
include g
theorem x_le {l i : ℕ} (hl : l ≤ i) (hi : i ≤ 2 ^ k) : X Q V k l ≤ X Q V k i :=
  (Int.cast_le (R:=ℝ)).mp (by simpa only [unitR] using g.ok.le 0 hl hi)
theorem X0 : X Q V k 0 = Q.x1 := g.ok.x0
theorem XN : X Q V k (2^k) = Q.x1 + Q.L1 := by
  simpa only [Gd.N,unitR] using g.ok.x1
theorem y_le {l i : ℕ} (hl : l ≤ i) (hi : i ≤ 2 ^ k) : Y Q V k l ≤ Y Q V k i :=
  (Int.cast_le (R:=ℝ)).mp (by simpa only [unitR] using g.ok.le 1 hl hi)
theorem Y0 : Y Q V k 0 = Q.x2 := g.ok.y0
theorem YN : Y Q V k (2^k) = Q.x2 + Q.L2 := by
  simpa only [Gd.N,unitR] using g.ok.y1
theorem Z0 : Z Q V k 0 = Q.t0 := g.ok.t0
theorem ZN : Z Q V k (2^k) = Q.t1 := by
  simpa only [Gd.N,unitR] using g.ok.t1

theorem rim_good (hu : ∀ i, u i < 2^k) (hr : Regular Pal P Q lam l)
    (hb : b ∈ old Wo lam) : Good Wo b ∧ Rim (2^k) u b.f := by
  obtain ⟨hm,hi⟩ := QG.SH.B.mem_old.mp hb
  have a := good_half hr.wf hm (hr.half b hm)
  obtain ⟨hx,hy,-⟩ := c0 Q V k u
  obtain ⟨ex,ey,-⟩ := g.ends hu
  have hx0 : Q.x1 ≤ (Wo).x1 := by rw [hx,← g.X0]; exact g.x_le (Nat.zero_le _) (hu 0).le
  have hy0 : Q.x2 ≤ (Wo).x2 := by rw [hy,← g.Y0]; exact g.y_le (Nat.zero_le _) (hu 1).le
  have hx1 : (Wo).x1+(Wo).L1 ≤ Q.x1+Q.L1 := by rw [ex,← g.XN];exact g.x_le (hu 0) le_rfl
  have hy1 : (Wo).x2+(Wo).L2 ≤ Q.x2+Q.L2 := by rw [ey,← g.YN];exact g.y_le (hu 1) le_rfl
  refine ⟨a.sub hx0 hy0 hx1 hy1 hi,?_⟩
  obtain ⟨⟨x1,x2⟩,y1,y2⟩ := (g.cell_x hu).mp hi.1
  have e := a.2.2.2.2.2
  generalize b.f = f at e ⊢
  cases f <;> simp only at e <;> try contradiction
  · exact locate0 g.x_strict (hu 0) x1 x2 (j:=0) g.ok.M0 (e.trans g.X0.symm)
  · exact locate1 g.x_strict (hu 0) x1 x2 le_rfl (by rw [g.XN];omega)
  · exact locate0 g.y_strict (hu 1) y1 y2 (j:=0) g.ok.M0 (e.trans g.Y0.symm)
  · exact locate1 g.y_strict (hu 1) y1 y2 le_rfl (by rw [g.YN];omega)

theorem old_empty (hu : Mid k u) (hr : Regular Pal P Q lam l) :
    old Wo lam = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun b hb => hu.no_rim _ (g.rim_good hu.lt hr hb).2

end Fit
end FH.C8
#print axioms FH.C8.Fit.rim_good
