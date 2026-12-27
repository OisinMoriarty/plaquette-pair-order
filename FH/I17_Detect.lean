/- Frozen temporal tile ⇒ the assigned slab's entire free activity lies in the exceptional set. -/
import FH.I17_Frost
import FH.I17_Room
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

theorem detect (h : R12.Fits A₀ V T)
    (hs : A₀.Sized u) (hd : 16*g.d ≤ u) (hr : reach g.n ≤ g.d)
    (m : g.Margin W.Q V) (hw : FH.U.WitOk rk W c Cb) (hv : BP.Valid W.Q W.wall W.G fl)
    (k : Ts17.frozen V (candRec rk (W.h fl) V) T) :
    g.pointer A₀ V ∈ g.cells W.Q ∧ Trigger g.n W fl (g.slab (g.pointer A₀ V)) := by
  obtain ⟨z,f⟩ := frost h k
  refine ⟨g.cell h z hs hd hr m,?_⟩
  intro i hi
  obtain ⟨mi,a,b⟩ := region_iff.mp hi
  rw [anchor_at] at mi
  obtain ⟨l,r⟩ := g.span a b
  obtain ⟨legal,w,run⟩ := hv
  have y {z₁ : Site} := g.inner (y:=z₁) (x:=anchor (fl.2.2 i)) h z hs hd hr mi
  have fr : seed g.n (anchor (fl.2.2 i)) (V.t0+A₀.t) (V.t0+A₀.t+2*g.ht)
      (presG W.Q W.wall W.G) fl :=
    frozen_near g.hn legal run f (fun _ hy => y hy) le_rfl i l r rfl
  exact affected_of_seed hw fr (fun _ hy _ => g.room h m (y hy)) le_rfl i l r rfl

#print axioms detect
end Grid
end FH.I17
