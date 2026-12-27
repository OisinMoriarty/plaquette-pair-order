/- Rounding changes either tangential length by at most 512, also on
   the coarsest level where the discrepancy of the whole cell matters. -/
import FH.J26_Near
import FH.J26_Box
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J27
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J26
variable {ε δ : ℝ} {q : J23.Slot}


def Rounded (E : Patch) (r : ℝ) := ∀ i, E.dir ≠ i → |size E i - r| ≤ 512

lemma dnat {x y : ℤ} (u : x < y)
    (h : |((y - x : ℤ):ℝ) - r| < 256 + 256 / 2^j) :
    |((y-x).toNat:ℝ) - r| ≤ 512 := by
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  linarith [div_le_self (by norm_num : (0:ℝ) ≤ 256) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j))]

lemma dx (h : Panel B T) (u : i < 2^T.j) :
    |((px B T.j (i+1)-px B T.j i).toNat:ℝ) - T.width B| ≤ 512 :=
  dnat (j:=T.j) (J22.axis_x h u).lt
    (FH.Fin.tile_width _ _ _ _ h.lat.1 h.lat.2.2.1 B.s 256 h.x _ _ u)

lemma dy (h : Panel B T) (u : i < 2^T.j) :
    |((py B T.j (i+1)-py B T.j i).toNat:ℝ) - T.width B| ≤ 512 :=
  dnat (j:=T.j) (J22.axis_y h u).lt
    (FH.Fin.tile_width _ _ _ _ h.lat.2.1 h.lat.2.2.2 B.s 256 h.y _ _ u)

lemma rounded (h : Panel B T) (V : Box) :
    Rounded ((J22.rect B T).rel V) (T.width B) := by
  have a := dx h h.h1
  have b := dy h h.h1
  have c := dy h h.h2
  have d := (J22.time h).2.2
  intro i
  cases p : T.f <;> fin_cases i <;>
    norm_num [J22.rect,p,J22.Rect.rel,size,d] <;> first | assumption | intro t; first | assumption | exact (t rfl).elim

end FH.J27
#print axioms FH.J27.rounded
