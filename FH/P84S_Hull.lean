/-
The affine map on refined cells is an automorphism of lower and upper
incidence. Therefore the operation of taking the unrefined hull commutes
with the map, including every seam and every choice of axes.
-/
import FH.P84S_Motion
open FH.PA
noncomputable section
namespace FH.P84S.Motion
variable (m : Motion) {d J : ℕ} [NeZero d] [NeZero J]

lemma next_x (z : Pl d × Fin J) :
    nxt z 0 = ((tj d ((z.1.1 : ℕ) + 1), z.1.2), z.2) := by
  change ((tj d ((z.1.1 : ℕ) + 1), tj d (z.1.2 : ℕ)), z.2) = _
  rw [Sign.tj_self]
lemma next_y (z : Pl d × Fin J) :
    nxt z 1 = ((z.1.1, tj d ((z.1.2 : ℕ) + 1)), z.2) := by
  change ((tj d (z.1.1 : ℕ), tj d ((z.1.2 : ℕ) + 1)), z.2) = _
  rw [Sign.tj_self]
lemma next_t (z : Pl d × Fin J) :
    nxt z 2 = (z.1, tj J ((z.2 : ℕ) + 1)) := rfl

theorem endpoints (z : Pl d × Fin J) (k : Fin 3) :
    let w := (m.rc (z, some k)).1
    (m.base z = w ∧ m.base (nxt z k) = nxt w k) ∨
      (m.base z = nxt w k ∧ m.base (nxt z k) = w) := by
  fin_cases k
  · have a := m.x.slot_low 0 z.1.1
    have b := m.x.slot_succ 0 z.1.1
    cases h : m.x.rev <;> simp [h] at a b
    · left; simp [next_x, rc, off, base, pl, a, b]
    · right; simp [next_x, rc, off, base, pl, a, b]
  · have a := m.y.slot_low 0 z.1.2
    have b := m.y.slot_succ 0 z.1.2
    cases h : m.y.rev <;> simp [h] at a b
    · left; simp [next_y, rc, off, base, pl, a, b]
    · right; simp [next_y, rc, off, base, pl, a, b]
  · have a := m.t.slot_low 1 z.2
    have b := m.t.slot_succ 1 z.2
    cases h : m.t.rev <;> simp [h] at a b
    · left; simp [next_t, rc, off, base, pl, a, b]
    · right; simp [next_t, rc, off, base, pl, a, b]

theorem on_hul {S : Finset (RC d J)} {z : Pl d × Fin J} (hz : z ∈ hul S) :
    m.base z ∈ hul (S.image m.rc) := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases (Finset.mem_filter.mp hz).2 with h | ⟨k, h | ⟨w, rfl, h⟩⟩
  · left; simpa only [rc_none] using Finset.mem_image_of_mem m.rc h
  · have hw : ((m.rc (z, some k)).1, some k) ∈ S.image m.rc := Finset.mem_image_of_mem _ h
    right; refine ⟨k, ?_⟩
    rcases m.endpoints z k with ⟨e,_⟩ | ⟨e,_⟩
    · left; rw [e]; exact hw
    · exact .inr ⟨_,e.symm,hw⟩
  · have hw : ((m.rc (w, some k)).1, some k) ∈ S.image m.rc := Finset.mem_image_of_mem _ h
    right; refine ⟨k, ?_⟩
    rcases m.endpoints w k with ⟨_,e⟩ | ⟨_,e⟩
    · exact .inr ⟨_,e.symm,hw⟩
    · left; rw [e]; exact hw

@[simp] theorem image_rc_twice (S : Finset (RC d J)) :
    (S.image m.rc).image m.rc = S := by
  rw [Finset.image_image]; simp [Function.comp_def]
@[simp] theorem image_base_twice (S : Finset (Pl d × Fin J)) :
    (S.image m.base).image m.base = S := by
  rw [Finset.image_image]; simp [Function.comp_def]

theorem hul_image (S : Finset (RC d J)) :
    hul (S.image m.rc) = (hul S).image m.base := by
  apply Finset.Subset.antisymm
  · intro z hz
    have h : m.base z ∈ hul S := by simpa only [image_rc_twice] using m.on_hul hz
    exact Finset.mem_image.mpr ⟨_,h,m.base_base z⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact m.on_hul hx

theorem hul_eq_image (S : Finset (RC d J)) (T : Finset (Pl d × Fin J)) :
    hul (S.image m.rc) = T.image m.base ↔ hul S = T := by
  rw [hul_image]
  constructor
  · intro h
    simpa only [image_base_twice] using congrArg (fun A => Finset.image m.base A) h
  · intro h; rw [h]

abbrev sbase (z : Sl d × Fin J) : Sl d × Fin J := m.base z

/-- Refining a set by all adjacent midpoints commutes with reflection. -/
theorem refined_image (S : Finset (Sl d × Fin J)) :
    SZr d J (S.image m.sbase) = (SZr d J S).image m.rc := by
  classical
  have key : ∀ S : Finset (Sl d × Fin J), ∀ c ∈ SZr d J S, m.rc c ∈ SZr d J (S.image m.sbase) := by
    intro V c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := (Finset.mem_filter.mp hc).2
    obtain ⟨z,_|k⟩ := c
    · rw [m.rc_none]; exact Finset.mem_image_of_mem m.sbase h
    · change (m.rc (z,some k)).1 ∈ V.image m.sbase ∨
        nxt (m.rc (z,some k)).1 k ∈ V.image m.sbase
      change z ∈ V ∨ nxt z k ∈ V at h
      rcases m.endpoints z k with ⟨a,b⟩ | ⟨a,b⟩
      · rw [← b, ← a]
        exact h.imp (Finset.mem_image_of_mem m.sbase) (Finset.mem_image_of_mem m.sbase)
      · rw [← a, ← b]
        exact h.symm.imp (Finset.mem_image_of_mem m.sbase) (Finset.mem_image_of_mem m.sbase)
  apply Finset.Subset.antisymm
  · intro c hc
    have h := key _ _ hc
    have dbl : (S.image m.sbase).image m.sbase = S := by
      rw [Finset.image_image]
      have e : m.sbase (d:=d) (J:=J) ∘ m.sbase = id := funext m.base_base
      rw [e, Finset.image_id]
    rw [dbl] at h
    exact Finset.mem_image.mpr ⟨_,h,m.rc_rc c⟩
  · intro c hc
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
    exact key _ _ hv
end FH.P84S.Motion
#print axioms FH.P84S.Motion.endpoints
#print axioms FH.P84S.Motion.hul_image
#print axioms FH.P84S.Motion.hul_eq_image
#print axioms FH.P84S.Motion.refined_image
