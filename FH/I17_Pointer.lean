/- A deterministic lattice cell two columns beyond each low edge, at the first strictly later tick. -/
import FH.I17_Levy
import FH.P12_Center
import FH.P12_Chron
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

def pointer (A₀ : R12.Panel) (V : Box) : Cell :=
  (((V.x1+A₀.x)/g.d+2,(V.x2+A₀.y)/g.d+2),⌊(V.t0+A₀.t)/g.ht⌋+1)

theorem extent (a : ℤ) :
    a + g.d ≤ (a/g.d+2)*(g.d:ℤ) ∧ (a/g.d+2)*(g.d:ℤ) ≤ a + 2*g.d := by
  have hp : (0:ℤ) < g.d := by exact_mod_cast g.hd
  have l := (Int.le_ediv_iff_mul_le hp).mp (le_refl (a/g.d))
  have u := (Int.ediv_lt_iff_lt_mul hp).mp (lt_add_one (a/g.d))
  constructor <;> linarith

theorem window (A₀ : R12.Panel) (V : Box) :
    V.t0+A₀.t < (g.slab (g.pointer A₀ V)).t0 ∧
    (g.slab (g.pointer A₀ V)).t0 ≤ V.t0+A₀.t+g.ht := by
  let s := V.t0 + A₀.t
  have l := (le_div_iff₀ g.ht_pos).mp (Int.floor_le (s/g.ht))
  have u := (div_lt_iff₀ g.ht_pos).mp (Int.lt_floor_add_one (s/g.ht))
  simp only [pointer,slab,Int.cast_add,Int.cast_one]
  exact ⟨u,by dsimp [s] at l;linarith⟩

theorem margin {x y : ℤ} {m : ℕ} (hr : reach g.n ≤ g.d) (he : 4*g.d ≤ m)
    (hx : x ∈ Finset.Ico ((a/g.d+2)*(g.d:ℤ)) ((a/g.d+2)*(g.d:ℤ)+g.d))
    (hy : (x-y).natAbs ≤ reach g.n) : y ∈ Finset.Ico a (a+m) := by
  rw [Finset.mem_Ico] at hx ⊢
  have := g.extent a
  omega

#print axioms window
#print axioms margin
end Grid
end FH.I17
