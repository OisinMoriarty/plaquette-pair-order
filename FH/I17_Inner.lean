/- The assigned slab's spatial footprint, enlarged by a full propagation radius, lies in the temporal tile. -/
import FH.I17_Pointer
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

theorem inner (h : R12.Fits A₀ V T) (ho : A₀.dir = 2)
    (hs : A₀.Sized u) (hd : 16*g.d ≤ u) (hr : reach g.n ≤ g.d)
    (mx : x ∈ (g.slab (g.pointer A₀ V)).sites) (hy : Near x y (reach g.n)) :
    y ∈ T.sites V := by
  have a := (hs.2.1 (by rw [ho];decide)).1
  have b := (hs.2.2.1 (by rw [ho];decide)).1
  have k : 4*g.d ≤ A₀.w := by exact_mod_cast (show 4*(g.d:ℝ) ≤ A₀.w by linarith)
  have l : 4*g.d ≤ A₀.h := by exact_mod_cast (show 4*(g.d:ℝ) ≤ A₀.h by linarith)
  rw [R12.sites_eq h ho]
  obtain ⟨hx,hz⟩ := Finset.mem_product.mp mx
  exact Finset.mem_product.mpr ⟨g.margin hr k hx hy.1,g.margin hr l hz hy.2⟩

theorem span (h : (g.slab (g.pointer A₀ V)).t0 ≤ s₀)
    (k : s₀ < (g.slab (g.pointer A₀ V)).t1) :
    V.t0+A₀.t < s₀ ∧ s₀ ≤ V.t0+A₀.t+2*g.ht := by
  have a := g.window A₀ V
  refine ⟨a.1.trans_le h,?_⟩
  change s₀ < (g.slab (g.pointer A₀ V)).t0 + g.ht at k
  linarith

#print axioms inner
#print axioms span
end Grid
end FH.I17
