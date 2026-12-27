/- Thickening a flat patch into a slab uses less than half its
   boundary clearance. -/
import FH.J26_Setup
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


lemma Setup.inside (e : Setup Q k cp o E r n) (h : E.dir ≠ 2 → (m:ℝ) = d)
    (hd : d ≤ (n:ℝ)+1) : In Q k cp o (wide E m d) := by
  intro u t ht
  obtain ⟨l₁,h₁,l₂,h₂,l₃,h₃⟩ := e.clear u t ht
  have x := e.room
  have y := e.half
  have z := e.sized.1
  unfold wide
  have w : 0 ≤ (E.w:ℝ) := Nat.cast_nonneg _
  have a : 0 ≤ (E.h:ℝ) := Nat.cast_nonneg _
  generalize E.dir = i at h ⊢
  fin_cases i <;> simp [Patch.Inside,wx,wy,wt] at h ⊢ <;>
    repeat' first | constructor | linarith

def cost (U a d σ : ℝ) (n : ℕ) := 8*d*fee U a d σ ((n:ℝ)+1)

lemma Setup.slide (e : Setup Q k cp o E r n)
    (s : J23.Frame P₀ c S Q a b lam C k cp U)
    (h : E.dir ≠ 2 → (m:ℝ) = d) (p : 1 ≤ d) (hd : d ≤ (n:ℝ)+1) :
    Diff S b Q lam k cp o E (side (wide E m d) E.dir true) (cost U a Q.s S.P.σ n) := by
  have f := slab s e.room p (hd.trans (e.span.trans e.upper)) hd
    (e.inside h hd) (e.narrow h p hd)
  rw [wide_side e.flat] at f
  exact f

lemma Setup.time (e : Setup Q k cp o E r n) (h : E.dir ≠ 2) :
    0 < E.dt := by
  have u : 0 < (n:ℝ) := by exact_mod_cast e.npos
  linarith [e.span,(e.sized.2.2.2 h).1]

end FH.J26
#print axioms FH.J26.Setup.slide
