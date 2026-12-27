/-
Each core-clock entry is separated from every interior plane at the coarser level. Each prescribed crossing is a legal move in the parent.
-/
import FH.C8_Inside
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
variable {Pal : Palette} {lam : Record} {f : Face → ℝ} {e : Ext} {S : State}
  {a ω Cm Csep A T R l L : ℝ} {v : V3_D}
  {d : CoreDatum} {ts : Fin d.n → ℝ} {hk : 5 ≤ k}

theorem datum_half (d : CoreDatum) (ts : Fin d.n → ℝ) : ∀ b ∈ (d.rcd ts).acts, b.kind = .half := by
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  rfl

theorem datum_clock (d : CoreDatum) (ts : Fin d.n → ℝ) :
    (d.rcd ts).clock = List.ofFn ts := by
  rw [Record.clock, List.filter_eq_self.mpr (show ∀ a ∈ (d.rcd ts).acts,
    decide (a.kind ≠ .added) = true from fun a ha => by simp [datum_half d ts a ha])]
  simp only [CoreDatum.rcd,List.map_ofFn];rfl

theorem plane_mult (V : Box) (k n i : ℕ) :
    tplane V (k+n) (i*2^n) = tplane V k i := by
  simp only [tplane,pow_add];push_cast;field_simp

namespace Mesh
variable (g : Mesh P c Q V k)
include g

theorem axis (hr : X.CoreRec P a ω v V k hk (d.rcd ts)) (i : Fin d.n) :
    ts i ∉ Sm3 (grid Q V k) := by
  rintro ⟨b,⟨b0,hb⟩,eq⟩
  change b < 2^k at hb
  have e : tplane V k b = ts i := by
    simpa only [grid,mul_one,Z,warp_in _ _ _ b0 hb] using eq
  have hm : ts i ∈ (d.rcd ts).clock := by rw [datum_clock]; exact List.mem_ofFn.2 ⟨i,rfl⟩
  have hn : b * 2 ^ dep P V k ≤ 2 ^ lastLevel P.B V.s := by rw [g.last,pow_add];gcongr
  have ht := hr.2.2.2.t3.2 _ hm _ hn
  rw [g.last,plane_mult,e,sub_self,abs_zero] at ht
  exact (Real.exp_pos _).not_ge ht

theorem passes_core (hd : Hops (coreBox V k hk) d) (hr : X.CoreRec P a ω v V k hk (d.rcd ts))
    (i : Fin d.n) :
    passes univ (boxes Q V k hk) Q (Sm3 (grid Q V k)) (ts i) (moves d i) := by
  have dt := g.toFit.layout.D
  have s := dt.sub none (mem_univ _)
  have t := times hr.2.2.2.wf i
  obtain ⟨h1,h2⟩ := (hd i).legal (s.1 (hd i).inn) (g.toFit.out_mem (hd i))
  refine ⟨h1,h2,s.2.1.trans_lt t.1,t.2.trans_le s.2.2,g.axis hr i,dt.kc (mem_univ none) ?_⟩
  change Kc (coreBox V k hk) _ _
  rw [Kc,moves,(hd i).half t];simp

theorem near_all (i : Jx k) : Near c (boxes Q V k hk (some i)) ∧
    (boxes Q V k hk (some i)).s = size V k :=
  ⟨g.toFit.near_cell (le_trans (by positivity) g.d1.cPb) (mem_skin.mp (ix_mem _ i)).1,rfl⟩

end Mesh
end FH.C8
#print axioms FH.C8.Mesh.passes_core
