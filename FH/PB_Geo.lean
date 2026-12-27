/-
FH.PB_Geo: **volume of balls of the path models `FH.PA.pm` and `FH.PB.pmB` about ANY point**, in particular about any cell (needed for the corrected structure of Part C: `B(z,5R)`, `z` a cell, l. 1215):
`#{z' : dist z z' ≤ ρ} ≤ 4 (2ρ+1)³ ≤ 108 ρ³` for `ρ ≥ 1` (`pm_ball_cell`, `pmB_ball_cell`), on every torus `d × d × J`. No axioms, no `sorry`.
-/
import FH.PB_PM
open FH.C FH.PA
noncomputable section
namespace FH.PB
/-- one coordinate -/
lemma cnt1 (p : ℕ) [NeZero p] (u r : ℝ) (hr : 0 ≤ r) : (((Finset.univ : Finset (Fin p)).filter fun n : Fin p => |cdf p ((n : ℕ) - u)| ≤ r).card : ℝ) ≤ 2 * r + 1 := by
  set A := (Finset.univ : Finset (Fin p)).filter fun n : Fin p => |cdf p ((n : ℕ) - u)| ≤ r
  have h1 : A.card ≤ (Finset.Icc ⌈u - r⌉ ⌊u + r⌋).card := by
    refine Finset.card_le_card_of_injOn (fun n : Fin p => ((n : ℕ) : ℤ) - p * round ((((n : ℕ) : ℝ) - u) / p)) (fun n hn => ?_) fun n _ n' _ h => ?_
    · have h := abs_le.1 (Finset.mem_filter.1 hn).2; unfold cdf at h
      rw [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]; push_cast
      constructor <;> linarith [h.1, h.2]
    · have h : ((n : ℕ) : ℤ) - p * round ((((n : ℕ) : ℝ) - u) / p) = ((n' : ℕ) : ℤ) - p * round ((((n' : ℕ) : ℝ) - u) / p) := h
      have m := congrArg (fun z : ℤ => z % p) h
      simp only [Int.sub_mul_emod_self_left] at m
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast n.2), Int.emod_eq_of_lt (by omega) (by exact_mod_cast n'.2)] at m
      exact Fin.ext (by exact_mod_cast m)
  have h2 : ((Finset.Icc ⌈u - r⌉ ⌊u + r⌋).card : ℝ) ≤ 2 * r + 1 := by
    rw [Int.card_Icc]
    have f := Int.floor_le (u + r); have c := Int.le_ceil (u - r)
    rcases le_total 0 (⌊u + r⌋ + 1 - ⌈u - r⌉) with h | h
    · have e : (((⌊u + r⌋ + 1 - ⌈u - r⌉).toNat : ℕ) : ℝ) = ((⌊u + r⌋ + 1 - ⌈u - r⌉ : ℤ) : ℝ) := by
        have := Int.toNat_of_nonneg h; exact_mod_cast this
      rw [e]; push_cast; linarith
    · rw [Int.toNat_of_nonpos h]; push_cast; linarith
  exact (Nat.cast_le.2 h1).trans h2
section
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- balls about any point -/
theorem ball_pt (q : ℝ × ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) : (((Finset.univ : Finset (RC d J)).filter fun c => dP d J (pos c) q ≤ r).card : ℝ) ≤ 4 * (2 * r + 1) ^ 3 := by
  classical
  let h1 : Option (Fin 3) → ℝ := fun o => if o = some 0 then 1/2 else 0
  let h2 : Option (Fin 3) → ℝ := fun o => if o = some 1 then 1/2 else 0
  let h3 : Option (Fin 3) → ℝ := fun o => 1/2 + if o = some 2 then 1/2 else 0
  let A := fun o => (Finset.univ : Finset (Fin d)).filter fun n : Fin d => |cdf d ((n : ℕ) - (q.1 - h1 o))| ≤ r
  let B := fun o => (Finset.univ : Finset (Fin d)).filter fun n : Fin d => |cdf d ((n : ℕ) - (q.2.1 - h2 o))| ≤ r
  let C := fun o => (Finset.univ : Finset (Fin J)).filter fun n : Fin J => |cdf J ((n : ℕ) - (q.2.2 - h3 o))| ≤ r
  have sub : ((Finset.univ : Finset (RC d J)).filter fun c => dP d J (pos c) q ≤ r) ⊆ (Finset.univ : Finset (Option (Fin 3))).biUnion fun o => ((A o ×ˢ B o) ×ˢ C o).image fun z => (z, o) := by
    intro c hc
    have h : dP d J (pos c) q ≤ r := (Finset.mem_filter.1 hc).2
    unfold dP at h; rw [max_le_iff, max_le_iff] at h
    obtain ⟨a, b, e⟩ := h
    refine Finset.mem_biUnion.2 ⟨c.2, Finset.mem_univ _, Finset.mem_image.2 ⟨c.1, ?_, rfl⟩⟩
    refine Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    · convert a using 3; simp only [pos, h1]; ring
    · convert b using 3; simp only [pos, h2]; ring
    · convert e using 3; simp only [pos, h3]; ring
  have k : ∀ o, ((((A o ×ˢ B o) ×ˢ C o).image fun z => (z, o)).card : ℝ) ≤ (2 * r + 1) ^ 3 := fun o => by
    refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_product]; push_cast
    have a := cnt1 d (q.1 - h1 o) r hr; have b := cnt1 d (q.2.1 - h2 o) r hr; have c := cnt1 J (q.2.2 - h3 o) r hr
    calc _ ≤ ((2 * r + 1) * (2 * r + 1)) * (2 * r + 1) := by
          refine mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) c (by positivity) (by positivity)
      _ = _ := by ring
  calc _ ≤ ((∑ o : Option (Fin 3), (((A o ×ˢ B o) ×ˢ C o).image fun z => (z, o)).card : ℕ) : ℝ) := Nat.cast_le.2 ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
    _ ≤ ∑ _o : Option (Fin 3), (2 * r + 1) ^ 3 := by push_cast; exact Finset.sum_le_sum fun o _ => k o
    _ = _ := by rw [Finset.sum_const, Finset.card_univ]; simp
theorem ball_cell (z : RC d J) {ρ : ℝ} (h : 1 ≤ ρ) : (((Finset.univ : Finset (RC d J)).filter fun z' => dP d J (pos z) (pos z') ≤ ρ).card : ℝ) ≤ 108 * ρ ^ 3 := by
  have e : ((Finset.univ : Finset (RC d J)).filter fun z' => dP d J (pos z) (pos z') ≤ ρ) = Finset.univ.filter fun z' => dP d J (pos z') (pos z) ≤ ρ := Finset.filter_congr fun z' _ => by rw [dP_symm]
  rw [e]; refine (ball_pt _ ρ (by linarith)).trans ?_
  calc 4 * (2 * ρ + 1) ^ 3 ≤ 4 * (3 * ρ) ^ 3 := by gcongr; linarith
    _ = _ := by ring
end
section
variable (d : ℕ) [NeZero d] (P : Params) (hor : Bool) (J : ℕ) [NeZero J]
/-- **balls of `FH.PB.pmB` about any cell** -/
theorem pmB_ball_cell {Cv : ℝ} (hC : 108 ≤ Cv) (z : (pmB d P hor J).Cell) {ρ : ℝ} (h : 1 ≤ ρ) :
    (((Finset.univ : Finset (RC d J)).filter fun z' => (pmB d P hor J).dist z z' ≤ ρ).card : ℝ) ≤ Cv * ρ ^ 3 := (ball_cell z h).trans (by gcongr)
/-- **balls of `FH.PA.pm` about any cell** -/
theorem pm_ball_cell {Cv : ℝ} (hC : 108 ≤ Cv) (z : (pm P hor d J).Cell) {ρ : ℝ} (h : 1 ≤ ρ) :
    (((Finset.univ : Finset (RC d J)).filter fun z' => (pm P hor d J).dist z z' ≤ ρ).card : ℝ) ≤ Cv * ρ ^ 3 := (ball_cell z h).trans (by gcongr)
/-- balls about anchors: the old clause `Geo.ball_card` -/
theorem pmB_ball_card {Cv : ℝ} (hC : 256 ≤ Cv) (a : (pmB d P hor J).Pt) {ρ : ℝ} (h : 1 ≤ ρ) : (((pmB d P hor J).B a ρ).card : ℝ) ≤ Cv * ρ ^ 3 := by
  refine (ball_pt (d := d) (J := J) a (ρ + 1/2) (by linarith)).trans ?_
  calc 4 * (2 * (ρ + 1/2) + 1) ^ 3 ≤ 4 * (4 * ρ) ^ 3 := by gcongr; linarith
    _ = 256 * ρ ^ 3 := by ring
    _ ≤ _ := by gcongr
end
end FH.PB
#print axioms FH.PB.pm_ball_cell
#print axioms FH.PB.pmB_ball_cell
#print axioms FH.PB.pmB_ball_card
