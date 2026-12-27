/-
FH.BR_Rank: the rank rule must read the crossing edges of the cube only (B.D3: "rank the crossing edges of this cube, and only these").
`RankOk` (B_Defs) does not say so. Every use of "the ranks used by a flag are made from the crossing edges of its own trial cubes" (after
B.9, used in B.10 Step 0 and for `λ` unchanged after a cut) needs `RankLoc`. Existence of a local rule is proved. 
-/
import FH.B_Rank
open MeasureTheory
noncomputable section
namespace FH.BR
open FH FH.B FH.Fin Classical

/-- `G` and `G'` have the same crossing edges of `Q`, with the same inner site, charge towards the inside, parity, face, inner base -/
structure SameCross (Q : Box) (G G' : Graph) : Prop where
  cr : G.crossing Q = G'.crossing Q
  site : ∀ e ∈ G.crossing Q, (G.inner Q e).site = (G'.inner Q e).site
  sne : ∀ e ∈ G.crossing Q, G.sne Q e = G'.sne Q e
  pe : ∀ e ∈ G.crossing Q, G.pe e = G'.pe e
  face : ∀ e ∈ G.crossing Q, G.face Q e = G'.face Q e
  base : ∀ e ∈ G.crossing Q, baseOf Q (G.inner Q e) = baseOf Q (G'.inner Q e)

theorem SameCross.refl (Q : Box) (G : Graph) : SameCross Q G G := by constructor <;> intros <;> rfl
theorem SameCross.symm {Q : Box} {G G' : Graph} (h : SameCross Q G G') : SameCross Q G' G := by
  constructor
  · exact h.cr.symm
  all_goals (intro e he; rw [← h.cr] at he)
  · exact (h.site e he).symm
  · exact (h.sne e he).symm
  · exact (h.pe e he).symm
  · exact (h.face e he).symm
  · exact (h.base e he).symm
theorem SameCross.trans {Q : Box} {G G' G'' : Graph} (h : SameCross Q G G') (h' : SameCross Q G' G'') : SameCross Q G G'' := by
  constructor
  · exact h.cr.trans h'.cr
  all_goals (intro e he; have he' := he; rw [h.cr] at he')
  · exact (h.site e he).trans (h'.site e he')
  · exact (h.sne e he).trans (h'.sne e he')
  · exact (h.pe e he).trans (h'.pe e he')
  · exact (h.face e he).trans (h'.face e he')
  · exact (h.base e he).trans (h'.base e he')

/-- the rank rule is a function of the crossing edges of the cube -/
def RankLoc (rk : RankRule) : Prop := ∀ Q G G', SameCross Q G G' → rk Q G = rk Q G'

instance : Nonempty Graph := ⟨Graph.empty⟩
def LabOk (G : Graph) : Prop := ∀ e ∈ G.E, G.ne e = -1 ∨ G.ne e = 0 ∨ G.ne e = 1

/-- the proposed caps depend on the crossing data only -/
theorem capAct_congr {Q : Box} {G G' : Graph} (h : SameCross Q G G') {e : ℕ} (he : e ∈ G.crossing Q) (l : ℕ) :
    G.capAct Q e l = G'.capAct Q e l := by
  unfold Graph.capAct
  simp only [h.site e he, h.sne e he, h.pe e he, h.face e he, h.base e he]
theorem capsOf_congr {rk : RankRule} (hrk : RankLoc rk) {Q : Box} {G G' : Graph} (h : SameCross Q G G') :
    capsOf rk Q G = capsOf rk Q G' := by
  unfold capsOf
  rw [← h.cr, hrk Q G G' h]
  refine List.map_congr_left fun e he => capAct_congr h ((Finset.mem_sort _).1 he) _

theorem capTree_congr {Q : Box} {G G' : Graph} (h : SameCross Q G G') (f : Face) : ∀ (m j : ℕ) (k : ℕ × ℕ),
    capTree G Q f m j k = capTree G' Q f m j k
  | 0, j, k => by
    unfold capTree
    congr 2
    rw [← h.cr]
    refine Finset.filter_congr fun e he => ?_
    unfold Graph.site2
    rw [h.face e he, h.site e he]
  | m + 1, j, k => by
    unfold capTree
    congr 1; funext i; exact capTree_congr h f m _ _

theorem Blocks_congr {v v' : ℕ → ℤ} {p : List ℕ} (h : Blocks v p) (hv : ∀ a ∈ p, v a = v' a) : Blocks v' p := by
  induction h with
  | nil => exact .nil
  | zero a l h1 h2 ih => exact .zero a l ((hv a (by simp)).symm.trans h1) (ih fun b hb => hv b (by simp [hb]))
  | pair a b l h1 h2 h3 ih =>
    have ha := hv a (by simp); have hb := hv b (by simp)
    exact .pair a b l (by rw [← ha]; exact h1) (by rw [← ha, ← hb]; exact h2) (ih fun b hb => hv b (by simp [hb]))
theorem OneSigned_congr {v v' : ℕ → ℤ} {p : List ℕ} (h : OneSigned v p) (hv : ∀ a ∈ p, v a = v' a) : OneSigned v' p := by
  rcases h with h | h
  · exact .inl fun a ha => by rw [← hv a ha]; exact h a ha
  · exact .inr fun a ha => by rw [← hv a ha]; exact h a ha

theorem Ranked_congr {v v' : ℕ → ℤ} {t : CapTree ℕ} {p r : List ℕ} (h : Ranked v t p r) (hv : ∀ a ∈ t.caps, v a = v' a) : Ranked v' t p r := by
  induction h with
  | leaf l p r h1 h2 h3 =>
    have : ∀ a ∈ p ++ r, v a = v' a := fun a ha => hv a (h1.mem_iff.1 ha)
    exact .leaf l p r h1 (Blocks_congr h2 fun a ha => this a (by simp [ha])) (OneSigned_congr h3 fun a ha => this a (by simp [ha]))
  | node c ps rs used rest q r hc hdis hs h1 h2 hu hr hm ih =>
    have : ∀ a ∈ q ++ r, v a = v' a := fun a ha => hv a (CapTree.mem_node.2 (hm a ha))
    exact .node c ps rs used rest q r (fun i => ih i fun a ha => hv a (CapTree.mem_node.2 ⟨i, ha⟩)) hdis hs
      (Blocks_congr h1 fun a ha => this a (by simp [ha])) (OneSigned_congr h2 fun a ha => this a (by simp [ha])) hu hr hm

/-- **A local rank rule exists.** -/
theorem rank_exists_loc (B : ℕ) : ∃ rk, RankOk B rk ∧ RankLoc rk := by
  obtain ⟨rk, h⟩ := rank_exists B
  let cl : Box → Graph → Graph → Prop := fun Q G G' => SameCross Q G G' ∧ ((∃ G'', SameCross Q G G'' ∧ LabOk G'') → LabOk G')
  have ex : ∀ Q G, ∃ G', cl Q G G' := by
    intro Q G
    by_cases h : ∃ G'', SameCross Q G G'' ∧ LabOk G''
    · obtain ⟨G'', a, b⟩ := h; exact ⟨G'', a, fun _ => b⟩
    · exact ⟨G, .refl Q G, fun h' => absurd h' h⟩
  have hcl : ∀ Q G G', SameCross Q G G' → cl Q G = cl Q G' := by
    intro Q G G' hs
    funext G''
    refine propext ⟨fun ⟨a, b⟩ => ⟨hs.symm.trans a, fun ⟨X, x, y⟩ => b ⟨X, hs.trans x, y⟩⟩,
      fun ⟨a, b⟩ => ⟨hs.trans a, fun ⟨X, x, y⟩ => b ⟨X, hs.symm.trans x, y⟩⟩⟩
  let rep : Box → Graph → Graph := fun Q G => Classical.epsilon (cl Q G)
  have hrep : ∀ Q G, cl Q G (rep Q G) := fun Q G => Classical.epsilon_spec (ex Q G)
  refine ⟨fun Q G => rk Q (rep Q G), ⟨?_, ?_, ?_, ?_⟩, fun Q G G' hs => ?_⟩
  · intro Q G; have s := (hrep Q G).1; rw [s.cr]; exact h.bij Q _
  · intro Q G e he e' he' hlt; have s := (hrep Q G).1
    rw [s.face e he, s.face e' he'] at hlt; rw [s.cr] at he he'
    exact h.faces Q _ e he e' he' hlt
  · intro Q G e he e' he' hf ht hlt; have s := (hrep Q G).1
    rw [s.face e he, s.face e' he'] at hf; rw [s.face e he] at ht; rw [s.cr] at he he'
    exact h.spat Q _ e he e' he' hf ht hlt
  · intro Q G f hQ hl hf
    obtain ⟨s, l⟩ := hrep Q G
    obtain ⟨p, r, a, b⟩ := h.temp Q (rep Q G) f hQ (l ⟨G, .refl Q G, hl⟩) hf
    refine ⟨p, r, ?_, b⟩
    rw [← capTree_congr s] at a
    exact Ranked_congr a fun e he => (s.sne e ((capTree_mem hQ f _ _ _ e).1 he).1).symm
  · show rk Q (Classical.epsilon (cl Q G)) = rk Q (Classical.epsilon (cl Q G')); rw [hcl Q G G' hs]

#print axioms rank_exists_loc
#print axioms capsOf_congr
end FH.BR
