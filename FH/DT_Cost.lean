/-
FH.DT_Cost. Bounding all support errors for the seam estimate in D.11.
The diameter tail is charged with a cubic decay using the sixth moment
in (A1). Contacts with a box face cost at most two incidence bounds.
-/
import FH.DT_Share
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.BR Classical
abbrev Inc (β : Finset Cell → ℝ) (B : ℝ) : Prop :=
  ∀ (z : Cell) (T : Finset (Finset Cell)), (∀ X ∈ T, z ∈ X) → ∑ X ∈ T, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ B

def hit (T : Finset Cell) (β : Finset Cell → ℝ) (X : Finset Cell) : ℝ := if ∃ z ∈ T, z ∈ X then β X else 0
def tail (m : ℕ) (β : Finset Cell → ℝ) (X : Finset Cell) : ℝ := if m ≤ 4 * cdiam X then β X else 0
def cost (m : ℕ) (T : Finset Cell) (Q : Box) (β δ : Finset Cell → ℝ) (X : Finset Cell) : ℝ :=
  2 * hit (bdC Q) β X + hit T (tail m β) X + hit T δ X
def major (m : ℕ) (T : Finset Cell) (Q : Box) (β δ : Finset Cell → ℝ) (Φ : Potential) (H : History) (X : Finset Cell) : ℝ :=
  (if Q.inside X then Φ X H else 0) + cost m T Q β δ X

variable {m : ℕ} {T : Finset Cell} {Q : Box} {β δ : Finset Cell → ℝ} {B ε : ℝ}

theorem hit_nn (b : ∀ X, 0 ≤ β X) (T X : Finset Cell) : 0 ≤ hit T β X := by
  unfold hit; split; exacts [b _,le_rfl]

theorem tail_nn (b : ∀ X, 0 ≤ β X) (m : ℕ) (X : Finset Cell) : 0 ≤ tail m β X := by
  unfold tail; split; exacts [b _,le_rfl]

theorem cost_nn (b : ∀ X, 0 ≤ β X) (d : ∀ X, 0 ≤ δ X) (X : Finset Cell) :
    0 ≤ cost m T Q β δ X :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hit_nn b _ _)) (hit_nn (tail_nn b m) _ _)) (hit_nn d _ _)

theorem tail_bound (hm : 0 < m) (b : ∀ X, 0 ≤ β X) (i : Inc β ε) (T : Finset Cell) :
    Summable (hit T (tail m β)) ∧ ∑' X, hit T (tail m β) X ≤ T.card * (64 / (m : ℝ) ^ 3 * ε) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine supp_sum' (tail_nn b m) (fun z S hS => ?_) T
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (i z S hS) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  have b0 := b X
  unfold tail
  split_ifs with h
  · rw [← mul_assoc]
    refine le_mul_of_one_le_left b0 ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    have h : (m:ℝ) ≤ 4 * cdiam X := by exact_mod_cast h
    have c : (0:ℝ) ≤ cdiam X := Nat.cast_nonneg _
    calc (m:ℝ) ^ 3 ≤ (4 * cdiam X) ^ 3 := by gcongr
      _ = 64 * (cdiam X : ℝ) ^ 3 := by ring
      _ ≤ 64 * (1 + (cdiam X : ℝ)) ^ 3 := by gcongr; linarith
      _ ≤ 64 * (1 + (cdiam X : ℝ)) ^ 6 := by gcongr <;> [linarith; norm_num]
  · positivity

theorem cost_bound (hm : 0 < m) (b : ∀ X, 0 ≤ β X) (d : ∀ X, 0 ≤ δ X) (i : Inc β ε) (j : Inc δ B) (T : Finset Cell) (Q : Box) :
    Summable (cost m T Q β δ) ∧
    ∑' X, cost m T Q β δ X ≤ 2 * ((bdC Q).card * ε) + T.card * (64 / (m : ℝ) ^ 3 * ε) + T.card * B := by
  obtain ⟨sb,hb⟩ : Summable (hit (bdC Q) β) ∧ ∑' X, hit (bdC Q) β X ≤ (bdC Q).card * ε := supp_sum b i _
  obtain ⟨sd,hd⟩ : Summable (hit T δ) ∧ ∑' X, hit T δ X ≤ T.card * B := supp_sum d j _
  obtain ⟨st,ht⟩ := tail_bound hm b i T
  refine ⟨((sb.mul_left 2).add st).add sd,?_⟩
  unfold cost
  rw [((sb.mul_left 2).add st).tsum_add sd,(sb.mul_left 2).tsum_add st,tsum_mul_left]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) ht) hd

theorem major_neg {Φ : Potential} {H : History} (emp : Φ ∅ H = 0) (ht : ∀ X, Q.inside X → X ⊆ T)
    (b : ∀ X, 0 ≤ β X) (d : ∀ X, 0 ≤ δ X) (X : Finset Cell) (h : major m T Q β δ Φ H X < 0) :
    X.Nonempty ∧ X ⊆ T := by
  have k := cost_nn (m := m) (T := T) (Q := Q) b d X
  unfold major at h
  by_cases hint : Q.inside X
  · refine ⟨?_, ht X hint⟩
    rw [if_pos hint] at h
    rcases X.eq_empty_or_nonempty with h0|h'
    · subst X; rw [emp] at h; linarith
    · exact h'
  · rw [if_neg hint] at h; linarith

theorem major_one {Φ : Potential} {Ψ : FHG.MPot} {H L : History} (hΨ : FHGR.U.PotOkM ε Ψ)
    (b : ∀ X H, |Ψ X H []| ≤ β X) (d : ∀ X, |Ψ X H [] - Φ X H| ≤ δ X)
    {z : Cell} (hz : z ∈ T) (hc : cm Q z) {a p : Site} {j : ℤ} (P : Period m p a j)
    (hA : ∀ X, Str Q X → AgreeOn (shiftCells a j X) (H.shift a j) L)
    (X : Finset Cell) (hx : z ∈ X) :
    (if 4 * cdiam X < m then Ψ (shiftCells a j X) L [] else 0) ≤ major m T Q β δ Φ H X := by
  have bh : 0 ≤ β X := (abs_nonneg _).trans (b X H)
  have dh : 0 ≤ δ X := (abs_nonneg _).trans (d X)
  have hp : ∀ H : History, Ψ (shiftCells a j X) (H.shift a j) [] = Ψ X H [] := fun H => hΨ.periods a j X H [] P.e1 P.e2
  let L' := L.shift (-a.1,-a.2) (-j)
  have eq : Ψ (shiftCells a j X) L [] = Ψ X L' [] := by
    have g := hp L'
    rwa [show L'.shift a j = L from unshift a j L] at g
  have hδ := (abs_le.1 (d X)).2
  have hβ := (abs_le.1 (b X H)).1
  have b0 : 0 ≤ hit (bdC Q) β X := by unfold hit; split <;> linarith
  have t0 : 0 ≤ tail m β X := by unfold tail; split <;> linarith
  have hT : ∃ z ∈ T, z ∈ X := ⟨z,hz,hx⟩
  unfold major cost
  rw [show hit T δ X = δ X from if_pos hT,show hit T (tail m β) X = tail m β X from if_pos hT]
  by_cases h : 4 * cdiam X < m
  swap
  · rw [if_neg h,tail,if_pos (not_lt.1 h)]
    split <;> linarith
  rw [if_pos h]
  by_cases B : ∃ z ∈ bdC Q, z ∈ X
  · have b' := (abs_le.1 (b X L')).2
    rw [eq,show hit (bdC Q) β X = β X from if_pos B]
    split <;> linarith
  have off : ∀ z ∈ X, z ∉ bdC Q := fun z h h' => B ⟨z,h',h⟩
  by_cases cn : FH.B.Conn X
  · have hs := cm_str (cm_all cn off hx hc) off
    have r := hΨ.reads (shiftCells a j X) _ _ [] [] (hA X hs) rfl
    rw [← r,hp H,if_pos hs.inside]
    linarith
  · rw [eq,hΨ.conn X cn]
    have e := hΨ.conn X cn H []
    split <;> linarith

end FH.DT
#print axioms FH.DT.major_one
