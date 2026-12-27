/-
The core is strictly internal on each spatial axis and in time. Every crossing move stays inside the outside box, and no inherited action lies in the core.
-/
import FH.C8_Good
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
variable {lam : Record} {v : Face → ℝ} {Pal : Palette}
namespace Fit
variable (h : Fit c Q V k)
include h

theorem tight :
    let C := coreBox V k h.big
    (Q.x1 < C.x1 ∧ C.x1 + C.L1 < Q.x1 + Q.L1) ∧
    (Q.x2 < C.x2 ∧ C.x2 + C.L2 < Q.x2 + Q.L2) ∧
    Q.t0 < C.t0 ∧ C.t1 < Q.t1 := by
  have hn := h.num
  have w := h.ok
  have a (d : Fin 3) := w.lt d (by decide : (0:ℕ) < 2) (by change 2 ≤ 2^k;omega)
  have b (d : Fin 3) := w.lt d (a:=2^k-2) (b:=(grid Q V k).M) (by change 2^k-2 < 2^k;omega) le_rfl
  have hx := bx_x (lo := start (2^k) none) (hi := stop (2^k) none) (ph := V.ph)
    (s := (coreBox V k h.big).s) w ((fam (by omega : 5 ≤ 2^k)).lt none (mem_univ _))
  dsimp only
  rw [← box_core Q]
  rw [hx.1,hx.2.1,hx.2.2.2,← w.x0,← w.y0,← w.t0]
  rw [w.x0,w.y0,← w.x1,← w.y1,← w.t1]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · rw [← w.x0];exact_mod_cast (show (((grid Q V k).X 0 0):ℝ) < ((grid Q V k).X 0 (2*(grid Q V k).R):ℝ) from a 0)
  · exact_mod_cast (show (((grid Q V k).X 0 ((2^k-2)*(grid Q V k).R)):ℝ) < ((grid Q V k).X 0 (grid Q V k).N:ℝ) from b 0)
  · rw [← w.y0];exact_mod_cast (show (((grid Q V k).X 1 0):ℝ) < ((grid Q V k).X 1 (2*(grid Q V k).R):ℝ) from a 1)
  · exact_mod_cast (show (((grid Q V k).X 1 ((2^k-2)*(grid Q V k).R)):ℝ) < ((grid Q V k).X 1 (grid Q V k).N:ℝ) from b 1)
  · exact a 2
  · exact b 2

theorem pad {x : Site} (hx : x ∈ (coreBox V k h.big).sites) :
    Q.x1 < x.1 ∧ x.1+1 < Q.x1 + Q.L1 ∧ Q.x2 < x.2 ∧ x.2+1 < Q.x2 + Q.L2 := by
  simp only [Box.sites,mem_product,mem_Ico] at hx
  obtain ⟨a,b,-⟩ := h.tight
  omega

theorem old_out (hr : Regular Pal P Q lam v) (b : Action) (hb : b ∈ lam.acts) :
    ¬ inB (coreBox V k h.big) b := by
  intro hin
  have p := h.pad hin.1
  have e := hr.half b hb
  obtain ⟨-,-,-,f,g⟩ := hr.wf _ hb
  have ht := (f e).1
  specialize g (by simp [e])
  generalize b.f = F at g ht
  cases F <;> simp only [Face.temporal,Bool.true_eq_false,e,forall_const] at ht g <;> omega

theorem out_mem {u w : Unit1} {f : Face} (hx : Crossing (coreBox V k h.big) u w f) :
    w.x ∈ Q.sites := by
  have p := h.pad hx.inn
  have a := hx.pos
  simp only [Box.sites,mem_product,mem_Ico]
  cases f <;> simp [nbr,Prod.ext_iff] at a <;> omega
end Fit
end FH.C8
#print axioms FH.C8.Fit.out_mem
