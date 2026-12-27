/-
  Inverse maps for the exterior-cut enumeration. These statements use
  actual shell locations, including b=1 and the two spatial directions.
-/
import FH.SH_BRods
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG FH.QF Finset
variable {b : ℕ} {r : CellRec} {u : N3} {h : Bool} {k : Fin r.n} {i : Ix}

theorem shell_back (hf : Front b u (facet (r.ev k) h)) :
    ∃ j : Rid b r, shell j = u ∧ sign j = !h ∧ j.2 = k := by
  have ht : 1 ≤ u 2 ∧ u 2 ≤ b := hf.2 2 (by
    unfold facet CutEv.fhi CutEv.flo
    split_ifs <;> decide)
  let x := trans (r.ev k).hor (u 0) (u 1)
  have hx : 1 ≤ x ∧ x ≤ b := by
    unfold x trans
    split
    · rename_i e; exact hf.2 1 (by cases h <;> simp [facet, CutEv.fhi, CutEv.flo, e, axis])
    · rename_i e; exact hf.2 0 (by cases h <;> simp [facet, CutEv.fhi, CutEv.flo, e, axis])
  refine ⟨((⟨x - 1, by omega⟩, ⟨u 2 - 1, by omega⟩, !h), k), ?_, rfl, rfl⟩
  have h1 : x - 1 + 1 = x := by omega
  have h2 : u 2 - 1 + 1 = u 2 := by omega
  have hr := hf.1
  simp only [shell, atRod, sign, cut, h1, h2]
  cases hh : (r.ev k).hor <;> cases h
    <;> simp [Rim, facet, CutEv.fhi, CutEv.flo, hh, axis, pos, Face.opp] at hr
    <;> funext l <;> fin_cases l <;> simp [x, trans, rod, hh, hr]

theorem coord_back (hi : i ∈ II b b b)
    (ho : if h then outHi b b r i k else outLo r i k) :
    ∃ j : Rid b r, coord j = i ∧ sign j = h ∧ j.2 = k := by
  obtain ⟨hx, hy, ht⟩ := mem_II.1 hi
  have ht' : trans (r.ev k).hor i.1 i.2.1 < b := by unfold trans; split <;> assumption
  refine ⟨((⟨_, ht'⟩, ⟨_, ht⟩, h), k), ?_, rfl, rfl⟩
  rcases i with ⟨u, v, w⟩
  simp only [coord, sign, cut]
  by_cases hh : (r.ev k).hor = true <;> by_cases he : h = true
    <;> simp [outHi, outLo, hh, he] at ho
    <;> simp [trans, hh, he] <;> omega

theorem facet_lat (e : CutEv) (h : Bool) : (facet e h).temporal = false := by
  unfold facet CutEv.fhi CutEv.flo
  split_ifs <;> rfl

theorem side_of_data {t t' : Fin r.n → ℝ} {a : Action} {f : Face} :
    a ∈ side (r.data t t') f ↔
    ∃ (k : Fin r.n) (h : Bool), facet (r.ev k) h = f ∧ a = half (r.ev k) h (if h then t k else t' k) := by
  rw [mem_side]
  constructor
  · rintro ⟨ha, rfl⟩
    rcases data_cases ha with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j, true, rfl, rfl⟩
    · exact ⟨j, false, rfl, rfl⟩
  · rintro ⟨j, h, rfl, rfl⟩
    refine ⟨?_, half_face ..⟩
    cases h
    · exact List.mem_append.2 (Or.inr (List.mem_ofFn.2 ⟨j, rfl⟩))
    · exact List.mem_append.2 (Or.inl (List.mem_ofFn.2 ⟨j, rfl⟩))

#print axioms shell_back
#print axioms coord_back
end FH.QG.SH.B
