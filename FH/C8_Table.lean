/-
A horizontal shared wall carries the same word on each side. Vertical shared walls have no inherited charge. This builds a single-valued table.
-/
import FH.C8_Total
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
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
open FH.QG.SH.B (diff)
variable {G : Type} [AddCommGroup G] {e : Letter → G}
open FH.QG.SH.B (plane side)
variable {F : Fin 3 → N3 → G} {z : Fin 3}

theorem time_sites (Q V : Box) (k : ℕ) (u : N3) :
    (cell Q V k (nx 2 u)).sites = (cell Q V k u).sites := by
  simp only [cell,Gd.bx,Box.sites,nx_n (by decide : (0:Fin 3) ≠ 2),
    nx_n (by decide : (1:Fin 3) ≠ 2)]

def read (e : Letter → G) (Q V : Box) (k : ℕ) (r : Record) (w : ℝ → Word) (u : N3) (f : Face) :=
  amount e (cell Q V k u) (blank (cell Q V k u) r w) f

def table (e : Letter → G) (Q V : Box) (k : ℕ) (r : Record) (w : ℝ → Word) (z : Fin 3) (u : N3) :=
  if u ∈ skin (2^k) then read e Q V k r w u (fl z) else read e Q V k r w (pv z u) (fh z)

namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g


local notation "B" => (blank Wo rr W₀)
local notation "B0" => (table e Q V k rr W₀)

theorem no_old (hu : u ∈ skin (2^k)) (hf : Loose k u f) :
    side B f = [] := by
  rw [side,blank_acts]
  exact cut_empty fun b hb eq => (g.inherited_good hu hb).2 (eq.symm ▸ hf)

theorem seam_read (h : (z,u) ∈ seams (2^k)) :
    read e Q V k rr W₀ (nx z u) (fl z) = read e Q V k rr W₀ u (fh z) := by
  obtain ⟨hu,hn⟩ := mem_seams.mp h
  by_cases hz : z = 2
  · subst z
    change (∑ x ∈ (cell Q V k (nx 2 u)).sites, e (W₀ (cell Q V k (nx 2 u)).t0 x)) =
      ∑ x ∈ (Wo).sites, e (W₀ (Wo).t1 x)
    rw [time_sites,(c0 Q V k (nx 2 u)).2.2,nx_s,(g.toFit.ends (mem_skin.mp hu).1).2.2.2]
  have p : (fl z).temporal = false ∧ (fh z).temporal = false := by fin_cases z <;> first | exact ⟨rfl,rfl⟩ | contradiction
  have a : Loose k (nx z u) (fl z) := by simpa [Loose,free_nx] using h
  have b : Loose k u (fh z) := (loose_fh z).mpr h
  simp [read,amount,p.1,p.2,g.no_old hn a,g.no_old hu b]

theorem value (hu : u ∈ skin (2^k)) (f : Face) :
    amount e Wo B f = (B0) (axis f) (plane u f) := by
  obtain ⟨z,rfl|rfl⟩ := QG.SH.B.repr f
  · simp only [QG.SH.B.axis_fh,QG.SH.B.plane_fh,table]
    split
    · exact (g.seam_read (z:=z) (u:=u) (mem_seams.mpr ⟨hu,‹_›⟩)).symm
    · rw [QF.pv_nx];rfl
  · simpa only [QG.SH.B.axis_fl,QG.SH.B.plane_fl,table,if_pos hu] using
      (show amount e Wo B (fl z) = read e Q V k rr W₀ u (fl z) from rfl)

theorem table_sum (w : ℝ → Word) (e : Letter → G) :
    ∑ u ∈ skin (2^k), ofl (table e Q V k rr w) u =
      ∑ u ∈ skin (2^k), net e (cell Q V k u) (blank (cell Q V k u) rr w) := by
  refine sum_congr rfl fun u hu => ?_
  exact (table_net (fun _ hb => g.layer_lat hu hb) (g.value hu)).symm

end Scene
end FH.C8
#print axioms FH.C8.Scene.table_sum
