/- For a fixed phase, all shifts assigning a given cell lie in a rectangle of volume at most 128 times the cell volume. -/
import FH.I17_Pointer
import FH.P12_Cell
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

def predict (A₀ : R12.Panel) (x : V3) (u : ℝ) (p : Cell) : V3 :=
  let R := g.slab p
  ((R.x1:ℝ)-A₀.x-x.1-1/2+(Lof u:ℝ)/2,
   (R.x2:ℝ)-A₀.y-x.2.1-1/2+(Lof u:ℝ)/2,
   R.t0-x.2.2+u/2-A₀.t)

def band (r y : ℝ) := Set.Icc (y-r) (y+r)

def capture (A₀ : R12.Panel) (x : V3) (u : ℝ) (p : Cell) :=
  let y := g.predict A₀ x u p
  band (4*g.d) y.1 ×ˢ (band (4*g.d) y.2.1 ×ˢ band g.ht y.2.2)

theorem ms : MeasurableSet (g.capture A₀ z₀ u p) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem volume_cap : volume (g.capture A₀ z₀ u p) = er (128 * (g.slab p).vol) := by
  have h (y r : ℝ) : volume (band r y) = er (2*r) := by
    rw [band,Real.volume_Icc];congr 1;ring
  simp only [capture,BP.vol3,h]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),g.vol]
  congr 1
  ring

theorem captured (hd : 256 ≤ g.d) (A₀ : R12.Panel) (ph : Phase) (x : V3) (u : ℝ) (v : V3) :
    v ∈ g.capture A₀ x u (g.pointer A₀ (cand ph x u v)) := by
  let V := cand ph x u v
  let R := g.slab (g.pointer A₀ V)
  have ext (a : ℤ) :
      (a:ℝ)+g.d ≤ (((a/g.d+2)*(g.d:ℤ):ℤ):ℝ) ∧
      (((a/g.d+2)*(g.d:ℤ):ℤ):ℝ) ≤ (a:ℝ)+2*g.d := by exact_mod_cast g.extent a
  have z₁ : (V.x1:ℝ)+A₀.x+g.d ≤ R.x1 ∧ (R.x1:ℝ) ≤ V.x1+(A₀.x:ℝ)+2*g.d := by
    rw [← Int.cast_add]; exact ext _
  have z₂ : (V.x2:ℝ)+A₀.y+g.d ≤ R.x2 ∧ (R.x2:ℝ) ≤ V.x2+(A₀.y:ℝ)+2*g.d := by
    rw [← Int.cast_add]; exact ext _
  have z₃ : V.t0+A₀.t < R.t0 ∧ R.t0 ≤ V.t0+A₀.t+g.ht := g.window _ _
  have h₁ : |(V.x1:ℝ)-(x.1 + 1/2 + v.1 - (Lof u:ℝ)/2)| ≤ 256 := rndR_near ph.o.1 ph.up1 _
  have h₂ : |(V.x2:ℝ)-(x.2.1 + 1/2 + v.2.1 - (Lof u:ℝ)/2)| ≤ 256 := rndR_near ph.o.2 ph.up2 _
  have h₃ : V.t0 = x.2.2+v.2.2-u/2 := rfl
  have r : 256 ≤ (g.d:ℝ) := by exact_mod_cast hd
  simp only [capture,predict,band,Set.mem_prod,Set.mem_Icc]
  exact ⟨⟨by linarith only [z₁,abs_le.mp h₁,r],by linarith only [z₁,abs_le.mp h₁,r]⟩,
    ⟨by linarith only [z₂,abs_le.mp h₂,r],by linarith only [z₂,abs_le.mp h₂,r]⟩,
    by linarith only [z₃,h₃],by linarith only [z₃,h₃]⟩

#print axioms volume_cap
#print axioms captured
end Grid
end FH.I17
