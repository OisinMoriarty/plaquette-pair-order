/- Geometric input for comparison with a thick interior slab. The
   available normal space is checked uniformly in the placement. -/
import FH.J26_Diff
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J26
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


def wide (E : Patch) (m : ℕ) (w : ℝ) : Patch :=
  ![wx E m,wy E m,wt E w] E.dir

structure Setup (Q : Box) (k cp : ℕ) (o : Site) (E : Patch) (r : ℝ) (n : ℕ) : Prop where
  npos : 0 < n
  room : 16 < floorSize Q.s k / 4
  half : (n:ℝ)+1 ≤ floorSize Q.s k / 2
  span : (n:ℝ)+1 ≤ r
  upper : r ≤ Q.s
  flat : size E E.dir = 0
  sized : E.Sized r
  clear : ∀ u : Draw Q.s k cp, ∀ t ∈ phases, E.Inside (plot Q k cp o u t) Q.s (floorSize Q.s k)

lemma flat_rect (B V : Box) (T : Tile) :
    let E := (J22.rect B T).rel V
    size E E.dir = 0 := by
  cases h : T.f <;> simp [J22.rect,h,J22.Rect.rel,size]

lemma wide_side (h : size E E.dir = 0) :
    side (wide E m d) E.dir false = E := by
  cases E with
  | mk i x y t w h' z =>
    fin_cases i <;> simp [size] at h <;> simp [side,wide,wx,wy,wt,xl,yl,tl,h]

lemma Setup.dims (e : Setup Q k cp o E r n) (i : Fin 3) (u : E.dir ≠ i) :
    r/2 ≤ size E i ∧ size E i ≤ 2*r := by
  fin_cases i
  · exact e.sized.2.1 u
  · exact e.sized.2.2.1 u
  · exact e.sized.2.2.2 u

lemma wide_dim (h : E.dir ≠ 2 → (m:ℝ) = d) (i : Fin 3) :
    size (wide E m d) i = if E.dir = i then d else size E i := by
  unfold wide
  generalize E.dir = j at *
  fin_cases i <;> fin_cases j <;> simp [wx,wy,wt,size] at h ⊢ <;> exact h

lemma Setup.narrow (e : Setup Q k cp o E r n) (h : E.dir ≠ 2 → (m:ℝ) = d)
    (hd : 1 ≤ d) (hn : d ≤ (n:ℝ)+1) : Narrow (wide E m d) E.dir d Q.s := by
  refine ⟨?_,by rw [wide_dim h,if_pos rfl],?_⟩
  · change 0 < size _ 2
    rw [wide_dim h]
    split
    · linarith
    · next u => linarith [(e.dims _ u).1,e.span]
  · intro i hi
    rw [wide_dim h,if_neg hi]
    obtain ⟨a,b⟩ := e.dims i hi
    constructor <;> linarith [e.span,e.upper]

end FH.J26
#print axioms FH.J26.Setup.narrow
