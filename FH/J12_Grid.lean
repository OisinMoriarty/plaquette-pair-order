/- Independently choose two spatial translations with prescribed
   residues and a time translation with a continuous unit phase. -/
import FH.J12_Rim
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J12
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b z v : V3_D} {n k cp : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ : ℝ}


def ns (d : ℝ) (k cp : ℕ) : ℕ := ⌊floorSize d k / cp⌋₊
def nt (d : ℝ) (k : ℕ) : ℕ := ⌊floorSize d k⌋₊
abbrev Draw (d : ℝ) (k cp : ℕ) := Fin (ns d k cp) × Fin (ns d k cp) × Fin (nt d k)

def base (cp : ℕ) (o : ℤ) (i : ℕ) : ℤ := o % cp + cp*i

def plot (Q : Box) (k cp : ℕ) (o : Site) (i : Draw Q.s k cp) (θ : ℝ) : Box :=
  let x := base cp o.1 i.1
  let y := base cp o.2 i.2.1
  {Q with x1 := x, x2 := y, t0 := θ + i.2.2.val, ph := ⟨(x,y),false,false,false⟩}

lemma base_dvd (cp : ℕ) (o : ℤ) (i : ℕ) : (cp:ℤ) ∣ base cp o i - o := by
  refine ⟨(i:ℤ)-o/cp,?_⟩
  unfold base
  rw [mul_sub]
  linarith [Int.emod_add_mul_ediv o (cp:ℤ)]

lemma Room.width (h : Room d k cp) : 2 ≤ floorSize d k := by
  have : (1:ℝ) ≤ cp := by exact_mod_cast h.2.1
  linarith [h.2.2.2.2]

lemma Room.counts (h : Room d k cp) :
    floorSize d k / 2 ≤ nt d k ∧ floorSize d k / (2 * cp) ≤ ns d k cp := by
  have a := Nat.lt_floor_add_one (floorSize d k)
  have b := Nat.lt_floor_add_one (floorSize d k / cp)
  have u : (1:ℝ) ≤ cp := by exact_mod_cast h.2.1
  have c : 0 < (cp:ℝ) := zero_lt_one.trans_le u
  have e : 2 ≤ floorSize d k / cp := (le_div_iff₀ c).2 h.2.2.2.2
  unfold nt ns
  rw [show floorSize d k / (2*cp) = floorSize d k / cp / 2 by field_simp]
  constructor <;> linarith [h.width]

lemma Room.draw (h : Room d k cp) : Nonempty (Draw d k cp) := by
  have a := h.width
  have u : (1:ℝ) ≤ cp := by exact_mod_cast h.2.1
  have c : 0 < (cp:ℝ) := zero_lt_one.trans_le u
  have h0 : 0 < floorSize d k := by linarith
  have m : 0 < ns d k cp := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) h.counts.2)
  have n : 0 < nt d k := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) h.counts.1)
  exact ⟨⟨0,m⟩,⟨0,m⟩,⟨0,n⟩⟩

end FH.J12
#print axioms FH.J12.Room.draw
