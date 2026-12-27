/- Choose a single slab thickness after the finite cutoff and cost
   threshold. Its fraction of the parent side stays fixed as j,n grow. -/
import FH.J28_Markov
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J29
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

open FH.J23 (Frame pin line slots radius cell tile width)
open FH.J21 (levels)

open FH.J27
variable {β ρ μ : ℝ} {L : ℕ}

open FH.J28
variable {g : ℕ → V3_D → ℝ} {Y : V3_D}


def scale (l : ℕ) := floorSize 1 l
def depth (d : ℝ) (l : ℕ) := ⌊3*floorSize d l⌋₊
def eps (ρ : ℝ) (l : ℕ) := ρ/4 * scale l

lemma scale_pos (l : ℕ) : 0 < scale l := by unfold scale floorSize; positivity
lemma scale_mul (d : ℝ) (l : ℕ) : floorSize d l = scale l * d := by
  unfold floorSize scale; rw [floorSize,div_mul_eq_mul_div,one_mul]

lemma thin {x : ℝ} (hx : 0 < x) : ∃ l, scale l ≤ x := by
  obtain ⟨l,h⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨l,le_trans ?_ h.le⟩
  unfold scale floorSize
  rw [div_pow,one_pow]
  gcongr
  · norm_num
  · omega

structure Choice (k L l : ℕ) (ρ U : ℝ) : Prop where
  small : 8 * scale l ≤ scale k
  short : 4 * scale l ≤ least k L
  bill : 64 * (1+U) * scale l ≤ ρ/4

lemma choose (k L : ℕ) (p : 0 < ρ) (u : 0 < U) :
    ∃ l, Choice k L l ρ U := by
  have a := scale_pos k
  have b := least_pos k L
  obtain ⟨l,h⟩ := thin (by positivity :
    0 < min (scale k / 8) (min (least k L / 4) (ρ / 4 / (64*(1+U)))))
  obtain ⟨v,w⟩ := le_min_iff.mp h
  obtain ⟨m,n⟩ := le_min_iff.mp w
  refine ⟨l,by linarith,by linarith,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp n

lemma deep {d : ℝ} {l : ℕ} (h : 1 ≤ floorSize d l) :
    0 < depth d l ∧ 2*floorSize d l ≤ depth d l ∧
    (depth d l:ℝ)+1 ≤ 4 * floorSize d l := by
  have a : 3*floorSize d l < depth d l + (1:ℝ) := Nat.lt_floor_add_one _
  have b : (depth d l:ℝ) ≤ 3*floorSize d l := Nat.floor_le (by linarith)
  have c : (0:ℝ) < depth d l := by linarith
  exact ⟨by exact_mod_cast c,by linarith,by linarith⟩

end FH.J29
#print axioms FH.J29.choose
