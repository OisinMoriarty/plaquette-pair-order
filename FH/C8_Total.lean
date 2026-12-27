/-
Both conservation laws are compatible on the entire two-layer shell before any fresh event. The endpoint words on inner seams can be arbitrary.
-/
import FH.C8_Charge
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

def blank (W : Box) (r : Record) (w : ℝ → Word) := layer W r w []

theorem blank_acts : (blank W r W₀).acts = old W r := by simp [blank,layer,recP,hv,old]

theorem net_flow (e : Letter → G) (W : Box) (r : Record) (w : ℝ → Word) :
    net e W (blank W r w) = flow e w W - ((old W r).map (diff e)).sum := by
  rw [net,blank_acts];rfl

theorem table_net (hl : ∀ b ∈ w.acts, b.f.temporal = false)
    (ha : ∀ f, amount e W w f = F (axis f) (plane u f)) :
    net e W w = ofl F u := by
  have hh (d : Fin 3) : F d (nx d u) = amount e W w (fh d) := by simp [ha]
  have hl' (d : Fin 3) : F d u = amount e W w (fl d) := by simp [ha]
  rw [net,ofl,Fin.sum_univ_three,hh,hh,hh,hl',hl',hl',split4 (A := G) _ hl]
  simp [Fin.sum_univ_two,amount,fh,fl,Face.temporal,QG.SH.B.pos,side,QG.Fc]
  abel

namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g


theorem total (hw : Ends Q C lam d W₀)
    (he : ∀ b b', Dual b b' → diff e b = -diff e b')
    (hq : net e Q lam = 0) (hc : net e C (d.rcd ts) = 0) :
    ∑ u ∈ skin (2^k), net e (cell Q V k u) (blank (cell Q V k u) rr W₀) = 0 := by
  simp_rw [net_flow]
  rw [sum_sub_distrib,g.end_sum,g.old_sum,flow_eq hw.w1 hw.w0 hq,
    flow_eq hw.hi hw.lo hc]
  simp only [inherited,List.map_append,List.sum_append,exchange he (g.hd.dual ts)]
  abel

theorem layer_lat (hu : u ∈ skin (2^k)) (hb : b ∈ (layer Wo rr W₀ E).acts) :
    b.f.temporal = false := by
  rcases mem_layer.mp hb with hb|hb
  · exact (g.inherited_good hu hb).1.2.2.1
  · exact (hv_lat _ _ _ hb).1

theorem total_int (hw : Ends Q C lam d W₀) :
    ∑ u ∈ skin (2^k), net Letter.n (cell Q V k u) (blank (cell Q V k u) rr W₀) = 0 :=
  g.total hw (fun _ _ h => h.2.2.2.1) g.reg.net g.hr.2.1

theorem total_par (hw : Ends Q C lam d W₀) :
    ∑ u ∈ skin (2^k), net Letter.par (cell Q V k u) (blank (cell Q V k u) rr W₀) = 0 :=
  g.total hw (fun _ _ h => h.2.2.2.2) g.reg.par g.hr.2.2.1

end Scene
end FH.C8
#print axioms FH.C8.Scene.total
#print axioms FH.C8.table_net
