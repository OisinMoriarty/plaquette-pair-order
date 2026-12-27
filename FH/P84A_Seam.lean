/-
A time seam through the spatial torus costs at most 9 d² in the exponent, independent of both slab heights.
-/
import FH.P84A_Charge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

def band (d : ℕ) : Finset Site :=
  Finset.Ico (-(d:ℤ)) (2*d) ×ˢ Finset.Ico (-(d:ℤ)) (2*d)

def plane (d : ℕ) (b : ℤ) := band d ×ˢ ({b} : Finset ℤ)

theorem plane_card (d : ℕ) (b : ℤ) : (plane d b).card = 9*d^2 := by
  rw [plane,band,Finset.card_product,Finset.card_product,Finset.card_singleton,
    Int.card_Ico,mul_one,show (2*(d:ℤ) - -(d:ℤ)).toNat = 3*d by omega]
  ring

theorem in_band (m : share d X ≠ 0) (hd : 4*cdiam X < d)
    {x : Cell} (h : x ∈ X) : x.1 ∈ band d := by
  obtain ⟨y,hy,hs⟩ := share_hit m
  have := PA.mem_dom.mp hs
  have r := dist_le h hy
  simp only [cdist] at r
  rw [band,Finset.mem_product,Finset.mem_Ico,Finset.mem_Ico]
  omega

theorem reaches (conn : FH.B.Conn X) {x y : Cell}
    (hx : x ∈ X) (hy : y ∈ X) (l : x.2 < b) (r : b ≤ y.2) :
    ∃ z ∈ X, z.2 = b := by
  have h := conn x hx y hy
  clear hy
  induction h with
  | refl => omega
  | @tail u v _ step ih =>
    rcases le_or_gt b u.2 with h|h
    · exact ih h
    have k := step.2
    unfold cdist at k
    exact ⟨v,step.1,by omega⟩

theorem meet_plane (m : share d X ≠ 0) (hd : 4*cdiam X < d) (conn : FH.B.Conn X)
    {x y : Cell} (hx : x ∈ X) (hy : y ∈ X) (l : x.2 < b) (r : b ≤ y.2) :
    ∃ z ∈ plane d b, z ∈ X := by
  obtain ⟨z,hz,t⟩ := reaches conn hx hy l r
  exact ⟨z,Finset.mem_product.2 ⟨in_band m hd hz,Finset.mem_singleton.2 t⟩,hz⟩

theorem path_relabel (p : Temporal.Path (b:ℝ) l l' w y z) (e : Site ≃ Site) :
    Temporal.Path (b:ℝ) (l.map (R3.tmap e 0)) (l'.map (R3.tmap e 0))
      (fun x => w (e.symm x)) (fun x => y (e.symm x)) (fun x => z (e.symm x)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine List.pairwise_map.2 ?_
    simpa [R3.tmap] using p.first_order
  · refine List.pairwise_map.2 ?_
    simpa [R3.tmap] using p.last_order
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hq
    simpa [R3.tmap] using p.first_time _ hv
  · intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hq
    simpa [R3.tmap] using p.last_time _ hv
  · rw [R3.run_map,p.first_run]
    rfl
  · rw [R3.run_map,p.last_run]
    rfl

theorem agree_left (p : Temporal.Path (b:ℝ) l l' w y z) (h : ∀ t ∈ X, t.2 < b) :
    AgreeOn X ⟨w,l++l'⟩ ⟨w,l⟩ := by
  intro q hq
  have u (t) (ht : t ∈ cellTime q.2) : t ≤ b := by
    have e : (q.2:ℝ)+1 ≤ b := by exact_mod_cast (show q.2 + 1 ≤ b by have := h _ hq; omega)
    exact ht.2.le.trans e
  refine ⟨fun t ht => congrFun (p.wordL (u t ht)) _,?_⟩
  have e : (l'.filter fun a => a.t ∈ cellTime q.2 ∧ ∃ x ∈ a.us, x.x = q.1) = [] := by
    refine List.filter_eq_nil_iff.2 fun a ha k => ?_
    exact (p.last_time a ha).not_ge (u _ (of_decide_eq_true k).1)
  simp only [List.filter_append,e,List.append_nil]

theorem agree_right (p : Temporal.Path (b:ℝ) l l' w y z) (h : ∀ t ∈ X, b ≤ t.2) :
    AgreeOn X ⟨w,l++l'⟩ ⟨y,l'⟩ := by
  intro q hq
  have u (t) (ht : t ∈ cellTime q.2) : (b:ℝ) ≤ t :=
    (Int.cast_le.mpr (h q hq)).trans ht.1
  refine ⟨fun t ht => congrFun (p.wordR (u t ht)) _,?_⟩
  have e : (l.filter fun a => a.t ∈ cellTime q.2 ∧ ∃ x ∈ a.us, x.x = q.1) = [] := by
    refine List.filter_eq_nil_iff.2 fun a ha k => ?_
    exact (p.first_time a ha).not_ge (u _ (of_decide_eq_true k).1)
  simp only [List.filter_append,e,List.nil_append]

theorem term_left (hΦ : FHG.PotOkM ε Φ) (p : Temporal.Path (b:ℝ) l l' w y z)
    (h : ∀ t ∈ X, t.2 < b) :
    Φ X (localH d X ⟨w,l++l'⟩) [] = Φ X (localH d X ⟨w,l⟩) [] := by
  apply hΦ.reads _ _ _ _ _ _ rfl
  unfold localH R3.hmap
  rw [List.map_append]
  exact agree_left (path_relabel p _) h

theorem term_right (hΦ : FHG.PotOkM ε Φ) (p : Temporal.Path (b:ℝ) l l' w y z)
    (h : ∀ t ∈ X, b ≤ t.2) :
    Φ X (localH d X ⟨w,l++l'⟩) [] = Φ X (localH d X ⟨y,l'⟩) [] := by
  apply hΦ.reads _ _ _ _ _ _ rfl
  unfold localH R3.hmap
  rw [List.map_append]
  exact agree_right (path_relabel p _) h

#print axioms plane_card
#print axioms meet_plane
#print axioms path_relabel
#print axioms term_left
#print axioms term_right
end FH.P84A
