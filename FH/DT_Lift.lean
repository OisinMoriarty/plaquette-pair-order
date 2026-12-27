/-
FH.DT_Lift. Letters and actions in a periodic lift at arbitrary placement.
The word is computed from the history at a site by running whole earlier
periods followed by a partial period.
-/
import FH.DT_Tor
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FHG
section
variable {m n : ℕ} (hm : 2 ≤ m) {w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (D : Dt m m w ts ev)
include hm D

theorem tv_lift {x : Site} (hx : winS m x) (q : En) :
    q ∈ TV (liftH m m w (b0 ts ev)).acts x ↔
      ∃ k : ℤ, (-2 ≤ k ∧ k ≤ 2) ∧ ∃ p ∈ Tx m ts ev x, shE m k p = q := by
  rw [liftH_eq]
  show q ∈ TV (chron _) x ↔ _
  rw [mem_TV_chron, mem_TVraw (by omega) D.ok, and_iff_right hx]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  constructor
  · rintro ⟨i,h1,h2,h3⟩
    exact ⟨(ts i,q.2), (mem_TVb x _).2 ⟨i,h1,rfl,h3⟩, Prod.ext h2.symm rfl⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨i,h1,h2,h3⟩ := (mem_TVb x p).1 hp
    exact ⟨i,h1,by simp only [shE,h2],h3⟩

theorem tv_word {x : Site} (hx : winS m x) {s : ℝ} (s0 : 0 ≤ s) (s1 : s < m) {j : ℤ} (hj : -2 ≤ j ∧ j ≤ 2) :
    wordAt w (liftH m m w (b0 ts ev)).acts (s + j * m) x = wordAt w (bT m ts ev) s (redT m x) := by
  let T := Tx m ts ev x
  let K := ([-2,-1,0,1,2] : List ℤ).filter fun k => decide (k < j)
  have hK : ∀ k, k ∈ K ↔ (-2 ≤ k ∧ k ≤ 2) ∧ k < j := by intro k; simp [K]; omega
  have so : K.Pairwise (· < ·) := (show ([-2,-1,0,1,2] : List ℤ).Pairwise (· < ·) by decide).filter _
  have n1 := nice_lift hm D
  have st : FH.R4.Srt T := srt_Tx hm D x
  have mr : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have tr : ∀ q ∈ T, 0 < q.1 ∧ q.1 < m := fun q hq => by
    obtain ⟨i,-,h,-⟩ := (mem_TVb x q).1 hq
    rw [h]; exact D.rng i
  have tsh : ∀ {k k' : ℤ}, k < k' → ∀ q ∈ T, ∀ q' ∈ T, (shE m k q).1 < (shE m k' q').1 := by
    intro k k' hk q hq q' hq'
    have hk' : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hk
    simp only [shE]
    nlinarith [(tr q hq).2,(tr q' hq').1,mul_le_mul_of_nonneg_right hk' mr.le]
  have keep : ∀ k : ℤ, ∀ p ∈ T, (shE m k p).1 ≤ s + j * m ↔ k < j ∨ (k = j ∧ p.1 ≤ s) := by
    intro k p hp
    have r := tr p hp
    simp only [shE]
    rcases lt_trichotomy k j with h|h|h
    · have hk : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact iff_of_true (by linarith [r.2,mul_le_mul_of_nonneg_right hk mr.le]) (Or.inl h)
    · subst k; simp
    · have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      exact iff_of_false (by linarith [r.1,mul_le_mul_of_nonneg_right hj mr.le]) (by omega)
  have clip : (TV (liftH m m w (b0 ts ev)).acts x).filter (fun q => decide (q.1 ≤ s + j * m)) =
      (K.flatMap fun k => T.map (shE m k)) ++ (T.filter fun q => decide (q.1 ≤ s)).map (shE m j) := by
    refine FH.R4.Srt.eq ((n1.srt x).filter _) ?_ fun q => ?_
    · unfold FH.R4.Srt
      rw [List.pairwise_append,List.pairwise_flatMap]
      refine ⟨⟨fun k _ => ?_,?_⟩,?_,?_⟩
      · rw [List.pairwise_map]; exact st.imp fun h => by simpa [shE] using h
      · refine so.imp fun {k k'} h q hq q' hq' => ?_
        obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hq
        obtain ⟨p',hp',rfl⟩ := List.mem_map.1 hq'
        exact tsh h p hp p' hp'
      · rw [List.pairwise_map]; exact (st.filter _).imp fun h => by simpa [shE] using h
      · intro q hq q' hq'
        obtain ⟨k,hk,hq⟩ := List.mem_flatMap.1 hq
        obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hq
        obtain ⟨p',hp',rfl⟩ := List.mem_map.1 hq'
        exact tsh ((hK k).1 hk).2 p hp p' (List.mem_of_mem_filter hp')
    · rw [List.mem_filter, tv_lift hm D hx, List.mem_append, List.mem_flatMap]
      simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, hK]
      constructor
      · rintro ⟨⟨k,hk,p,hp,rfl⟩,h⟩
        rcases (keep k p hp).1 h with h|⟨rfl,h⟩
        · exact Or.inl ⟨k,⟨hk,h⟩,p,hp,rfl⟩
        · exact Or.inr ⟨p,⟨hp,by simpa [shE] using h⟩,rfl⟩
      · rintro (⟨k,⟨hk,h⟩,p,hp,rfl⟩|⟨p,⟨hp,h⟩,rfl⟩)
        · exact ⟨⟨k,hk,p,hp,rfl⟩,(keep k p hp).2 (Or.inl h)⟩
        · exact ⟨⟨j,hj,p,hp,rfl⟩,(keep j p hp).2 (Or.inr ⟨rfl,h⟩)⟩
  have a := wordAt_site n1.one n1.dst (fun x => by rw [TV_chron (n1.one x) (n1.dst x) (n1.srt x)]; exact n1.rn x) (s + j * m) x
  have rb : chain T (w (redT m x)) = some (w (redT m x)) := D.run _
  rw [TV_chron (n1.one x) (n1.dst x) (n1.srt x), clip] at a
  change some (wordAt w _ _ x) = chain _ (w x) at a
  rw [chain_append, ← D.per x, chain_rep rb, Option.bind_some, chain_sh, ← word_T hm D] at a
  exact Option.some.inj a
end
end FH.DT
#print axioms FH.DT.tv_word
