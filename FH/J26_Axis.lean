/- Each side of a rectangular slab retains the slab's clearance and
   its two tangential dimensions. -/
import FH.J25_Strip
import FH.J24_Div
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


def side (E : Patch) (i : Fin 3) (p : Bool) : Patch :=
  if p then ![xr E,yr E,tr E] i else ![xl E,yl E,tl E] i

lemma side_dir : (side E i₀ p).dir = i₀ := by
  fin_cases i₀ <;> cases p <;> rfl

lemma side_dim (h : i₀ ≠ i₁) : size (side E i₀ p) i₁ = size E i₁ := by
  fin_cases i₀ <;> fin_cases i₁ <;> cases p <;> first | rfl | exact (h rfl).elim

lemma side_time (h : 0 ≤ E.dt) : 0 ≤ (side E i₀ p).dt := by
  fin_cases i₀ <;> cases p <;> first | exact h | exact le_rfl

lemma side_in (h : 0 ≤ E.dt) (a : In Q k cp o E) :
    In Q k cp o (side E i₀ p) := by
  intro u t ht
  obtain ⟨x,x',y,y',z,z'⟩ := a u t ht
  have w : 0 ≤ (E.w:ℝ) := Nat.cast_nonneg _
  have f : 0 ≤ (E.h:ℝ) := Nat.cast_nonneg _
  fin_cases i₀ <;> cases p <;>
    simp [Patch.Inside,side,xl,xr,yl,yr,tl,tr,x,y,z,x',y',z'] <;>
    repeat' first | constructor | linarith

structure Narrow (E : Patch) (i : Fin 3) (r d : ℝ) : Prop where
  dt : 0 < E.dt
  thin : size E i = r
  long : ∀ j, i ≠ j → r/2 ≤ size E j ∧ size E j ≤ 2*d

lemma narrow_band (h : Narrow E i₀ r d) (hr : 0 ≤ r) (u : i₀ ≠ i₁) :
    ∃ i₂, Band (side E i₁ p) i₂ r ∧ size (side E i₁ p) i₂ ≤ 2*d := by
  obtain ⟨l,v,w⟩ : ∃ l, i₀ ≠ l ∧ i₁ ≠ l := by
    revert u; clear h
    exact (by decide : ∀ i j : Fin 3, i ≠ j → ∃ l, i ≠ l ∧ j ≠ l) i₀ i₁
  have y := side_dim (E:=E) (p:=p) w
  refine ⟨l,⟨by rw [side_dir]; exact w.symm,side_time h.dt.le,
      y.symm ▸ (h.long l v).1,?_⟩,y.symm ▸ (h.long l v).2⟩
  intro j j₁ j₂
  rw [side_dir] at j₁
  have eq : i₀ = j := by omega
  rw [side_dim j₁.symm,← eq,h.thin]
  constructor <;> linarith

end FH.J26
#print axioms FH.J26.narrow_band
