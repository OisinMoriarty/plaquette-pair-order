/-
One pin_charged cell for each cover copy of a free pin, with no extra surface charge.
-/
import FH.CY_PLift
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FHG
variable {i k : Fin n} {p q : ℤ × ℤ × ℤ}

def fan := (cps 3).length

def copiesVia (L : List (ℤ × ℤ × ℤ)) (d J : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : Finset Cell :=
  (L.toFinset ×ˢ (Finset.univ.filter fun i => (ev i).isPin = true)).image
    fun pi => (C13.firstSite (rawE d J ts ev pi.1 pi.2).us,⌊(rawE d J ts ev pi.1 pi.2).t⌋)

abbrev copies := @copiesVia n (cps 3)

theorem copies_size :
    (copies d J ts ev).card ≤ fan * nPins ⟨n,ts,ev⟩ := by
  unfold copies copiesVia
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul (List.toFinset_card_le _) le_rfl

theorem copy_unit (h : (ev i).isPin = true) (k : u ∈ (rawE d J ts ev p i).us) :
    C13.firstSite (rawE d J ts ev p i).us = u.x := by
  simp only [rawE] at k ⊢
  cases a : ev i with
  | move _ _ _ _ _ _ => rw [a] at h; contradiction
  | pin _ _ _ =>
    rw [a] at k
    simp only [FreeEvent.units,List.map_cons,List.map_nil,List.filter_cons,List.filter_nil] at k ⊢
    split_ifs at k ⊢
    · rw [List.mem_singleton] at k
      rw [k];rfl
    contradiction

theorem copied_at (L : List (ℤ × ℤ × ℤ)) (m : p ∈ L)
    (hp : (ev i).isPin = true) (hu : u ∈ (rawE d J ts ev p i).us) :
    (u.x,⌊(rawE d J ts ev p i).t⌋) ∈ copiesVia L d J ts ev :=
  Finset.mem_image.mpr ⟨(p,i),Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩,
    Prod.ext (copy_unit (d:=d) (J:=J) (ts:=ts) (ev:=ev) (i:=i) (p:=p) hp hu) rfl⟩

theorem pin_copy (L : List (ℤ × ℤ × ℤ)) (h : FH.PA.pinIn X H)
    (r : ∀ a ∈ H.acts, ∃ p ∈ L, (-2 ≤ p.2.2 ∧ p.2.2 ≤ 2) ∧ ∃ i, a = rawE d J ts ev p i) :
    hits (copiesVia L d J ts ev) X := by
  obtain ⟨a,ha,hp,u,hu,⟨x,j⟩,hx,hx',ht⟩ := h
  change x = u.x at hx'
  have e : ⌊a.t⌋ = j := Int.floor_eq_iff.mpr ht
  subst x
  rw [←e] at hx
  refine ⟨_,?_,hx⟩
  obtain ⟨p,m,_,i,eq⟩ := r a ha
  rw [eq] at hp hu ⊢
  exact copied_at (d:=d) (J:=J) (u:=u) (p:=p) (i:=i) (ts:=ts) (ev:=ev) L m hp hu

theorem pin_charged (h : FH.PA.pinIn X (liftH d J w (b0 ts ev))) :
    hits (copies d J ts ev) X :=
  pin_copy (d:=d) (J:=J) (ts:=ts) (ev:=ev) (cps 3) h
    (fun a ha => (mem_raw ts ev a).mp ((chron_perm (raw d J ts ev)).mem_iff.mp ha))

#print axioms pin_charged
end FH.CY
