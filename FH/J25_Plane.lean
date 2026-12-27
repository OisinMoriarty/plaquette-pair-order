/- Split an occupation reading by a disjoint tile partition. -/
import FH.J25_Pieces
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J25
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


lemma sites (h : (m:ℝ) ≤ size E i₀) (v : i₀ ≠ 2) (V : Box) :
    E.sites V = (left E i₀ m).sites V ∪ (right E i₀ m).sites V ∧
    Disjoint ((left E i₀ m).sites V) ((right E i₀ m).sites V) := by
  fin_cases i₀
  · change (m:ℝ) ≤ E.w at h
    have u : m ≤ E.w := by exact_mod_cast h
    constructor
    · ext x
      simp [Patch.sites,left,right,wx,Int.natCast_sub u]
      omega
    · rw [Finset.disjoint_left]
      intro x
      simp [Patch.sites,left,right,wx]
      omega
  · change (m:ℝ) ≤ E.h at h
    have u : m ≤ E.h := by exact_mod_cast h
    constructor
    · ext x
      simp [Patch.sites,left,right,wy,Int.natCast_sub u]
      omega
    · rw [Finset.disjoint_left]
      intro x
      simp [Patch.sites,left,right,wy]
      omega
  · exact False.elim (v rfl)


lemma sites_sum (h : (m:ℝ) ≤ size E i₀) (v : i₀ ≠ E.dir)
    (he : E.dir = 2) (P : Params) (V : Box) (lam : Record) (ℓ : List Ev) :
    face P V lam ℓ E = face P V lam ℓ (left E i₀ m) + face P V lam ℓ (right E i₀ m) := by
  rw [he] at v
  obtain ⟨a,b⟩ := sites h v V
  have lo : (left E i₀ m).t = E.t := by fin_cases i₀ <;> rfl
  have hi : (right E i₀ m).t = E.t := by
    fin_cases i₀
    · rfl
    · rfl
    · exact False.elim (v rfl)
  simp only [face,Patch.flux,left_dir,right_dir,he,if_true,lo,hi,a,count,
    Finset.sum_union b,Finset.card_union_of_disjoint b,Int.cast_add,Nat.cast_add]
  ring

end FH.J25
#print axioms FH.J25.sites_sum
