/- Every assigned temporal slab lies in the witness and avoids its boundary layer. -/
import FH.I17_Inner
import FH.I17_Deep
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
open FH.QG.SH.Gauge
namespace Grid
variable (g : Grid) {p q : Cell} {a b : ℤ} {s₀ : ℝ}
variable {A₀ : R12.Panel} {ρ : Cnd} {ph : Phase}

def Margin (Q V : Box) := ∀ z ∈ V.set, Q.deep z (20+2*g.ht)

theorem room (h : R12.Fits A₀ V T) (m : g.Margin Q V)
    (hy : y ∈ T.sites V) (l : V.t0+A₀.t < s₀) (r : s₀ ≤ V.t0+A₀.t+2*g.ht) :
    Q.deep ((y.1:ℝ),y.2,s₀) 20 := by
  have s : y ∈ V.sites := (Finset.mem_filter.mp hy).1
  have a := h.down
  have b := h.up
  have d := h.duration
  have k := stationary s (show V.t0 ≤ V.t0+A₀.t by linarith)
    (show V.t0+A₀.t ≤ V.t1 by unfold Box.t1; linarith)
  exact g.forward (m _ k) le_rfl l r

theorem cell (h : R12.Fits A₀ V T) (ho : A₀.dir = 2)
    (hs : A₀.Sized u) (hd : 16*g.d ≤ u) (hr : reach g.n ≤ g.d)
    (m : g.Margin Q V) : g.pointer A₀ V ∈ g.cells Q := by
  rw [g.mem]
  intro z hz
  obtain ⟨hx,a,b⟩ := region_iff.mp hz
  obtain ⟨l,r⟩ := g.span a b
  exact region_iff.mpr (deep_in (g.room h m (g.inner h ho hs hd hr hx (Near.self ..)) l r))

#print axioms cell
end Grid
end FH.I17
