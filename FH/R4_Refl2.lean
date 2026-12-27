/-
FH.R4_Refl2: two histories that show the same units and the same initial letters at the sites of `X` agree on `X` (`agree`); images under a bijection of the sites (`hmap`).
No axioms, no `sorry`.
-/
import FH.R4_Refl1
import FH.R3_Pot
noncomputable section
namespace FH.R4
open FH
structure Nice (h : History) : Prop where
  one : ∀ x, One h.acts x
  dst : ∀ x, Dst h.acts x
  srt : ∀ x, Srt (TV h.acts x)
  rn : ∀ x, ∃ c, chain (TV h.acts x) (h.w x) = some c
theorem TV_chron {l : List Timed} {x : Site} (h1 : One l x) (h2 : Dst l x) (h3 : Srt (TV l x)) : TV (chron l) x = TV l x :=
  (srt_chron h1 h2).eq h3 fun _ => mem_TV_chron
open Classical in
/-- the list that `AgreeOn` compares, from the units at the site -/
theorem list_TV {l : List Timed} {x : Site} (h : One l x) (S : Set ℝ) :
    (l.filter fun a => decide (a.t ∈ S ∧ ∃ u ∈ a.us, u.x = x)).map (fun a => (a.t, a.us.filter (fun u => decide (u.x = x)), a.pin)) =
      ((TV l x).filter fun q => decide (q.1 ∈ S)).map fun q => (q.1, [(⟨x, q.2.1, q.2.2.1⟩ : Unit1)], q.2.2.2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : TV (a :: l) x = UV x a ++ TV l x := rfl
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h1 := h a (List.mem_cons_self ..)
    rw [e, List.filter_append, List.map_append, ← ih, List.filter_cons]
    rcases hu : a.us.filter (fun u => decide (u.x = x)) with _ | ⟨u, _ | ⟨u', r⟩⟩
    · 
      have : ¬ ∃ u ∈ a.us, u.x = x := fun ⟨u, h1, h2⟩ => by
        have : u ∈ a.us.filter fun u => decide (u.x = x) := List.mem_filter.2 ⟨h1, by simpa using h2⟩
        rw [hu] at this; simp at this
      rw [if_neg (by simp only [decide_eq_true_eq]; exact fun h => this h.2)]
      have : UV x a = [] := by unfold UV; rw [hu]; rfl
      rw [this]; rfl
    · 
      have m : u ∈ a.us.filter fun u => decide (u.x = x) := by rw [hu]; simp
      have m1 := List.mem_filter.1 m
      have m2 : u.x = x := by simpa using m1.2
      have : UV x a = [(a.t, u.a, u.a', a.pin)] := by unfold UV; rw [hu]; rfl
      rw [this]
      by_cases ht : a.t ∈ S
      · rw [if_pos (by simp only [decide_eq_true_eq]; exact ⟨ht, u, m1.1, m2⟩)]
        simp only [List.map_cons, hu, List.filter_cons, ht, decide_true, if_true, List.filter_nil, List.map_nil, List.singleton_append]
        rw [← m2]
      · rw [if_neg (by simp only [decide_eq_true_eq]; exact fun h => ht h.1)]
        simp [List.filter_cons, ht]
    · rw [hu] at h1; simp at h1
/-- **agreement from the units site by site** -/
theorem agree {h h' : History} (n : Nice h) (n' : Nice h') {X : Finset Cell} (H : ∀ z ∈ X, h.w z.1 = h'.w z.1 ∧ ∀ q, q ∈ TV h.acts z.1 ↔ q ∈ TV h'.acts z.1) : AgreeOn X h h' := by
  classical
  intro z hz
  obtain ⟨h1, h2⟩ := H z hz
  have e : TV h.acts z.1 = TV h'.acts z.1 := (n.srt _).eq (n'.srt _) h2
  have c : ∀ {h : History}, Nice h → ∀ x, TV (chron h.acts) x = TV h.acts x := fun n x => TV_chron (n.one x) (n.dst x) (n.srt x)
  refine ⟨fun t _ => ?_, ?_⟩
  · have a := wordAt_site n.one n.dst (fun x => by rw [c n]; exact n.rn x) t z.1
    have b := wordAt_site n'.one n'.dst (fun x => by rw [c n']; exact n'.rn x) t z.1
    rw [c n, h1, e] at a; rw [c n'] at b
    exact Option.some.inj (a.trans b.symm)
  · have a := list_TV (n.one z.1) (cellTime z.2)
    have b := list_TV (n'.one z.1) (cellTime z.2)
    rw [e] at a
    refine Eq.trans ?_ ((a.trans b.symm).trans ?_) <;> congr!
/-! ## Images under a bijection of the sites -/
open FH.R3
theorem filt_map (e : Site ≃ Site) (us : List Unit1) (x : Site) : (us.map (umap e)).filter (fun u => decide (u.x = e x)) = (us.filter fun u => decide (u.x = x)).map (umap e) := by
  rw [List.filter_map]; congr 1; refine List.filter_congr fun u _ => ?_; simp [umap]
theorem TV_map (e : Site ≃ Site) (l : List Timed) (x : Site) : TV (l.map (tmap e 0)) (e x) = TV l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have k : ∀ (a : Timed) l x, TV (a :: l) x = UV x a ++ TV l x := fun _ _ _ => rfl
    rw [List.map_cons, k, k, ih]; congr 1
    unfold UV tmap; dsimp only; rw [filt_map, List.map_map]
    refine List.map_congr_left fun u _ => ?_
    simp [umap]
theorem nice_map (e : Site ≃ Site) {h : History} (n : Nice h) : Nice (hmap e 0 h) := by
  have s : ∀ x, x = e (e.symm x) := fun x => (e.apply_symm_apply x).symm
  refine ⟨fun x a ha => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [s x]; unfold tmap; dsimp only; rw [filt_map, List.length_map]; exact n.one _ b hb
  · show List.Pairwise _ (h.acts.map (tmap e 0))
    rw [List.pairwise_map]
    refine (n.dst (e.symm x)).imp fun {a b} H ⟨u, hu, hx⟩ ⟨v, hv, hy⟩ => ?_
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 hu
    obtain ⟨v0, hv0, rfl⟩ := List.mem_map.1 hv
    have := H ⟨u0, hu0, by rw [← hx]; simp [umap]⟩ ⟨v0, hv0, by rw [← hy]; simp [umap]⟩
    simpa [tmap] using this
  · rw [s x]; show Srt (TV (h.acts.map (tmap e 0)) _); rw [TV_map]; exact n.srt _
  · obtain ⟨c, hc⟩ := n.rn (e.symm x)
    refine ⟨c, ?_⟩
    have : TV (hmap e 0 h).acts x = TV h.acts (e.symm x) := by
      conv_lhs => rw [s x]
      exact TV_map e _ _
    rw [this]; exact hc
#print axioms agree
#print axioms nice_map
end FH.R4
