/-
The five-period window never truncates an event visible on a support with nonzero torus coefficient.
-/
import FH.CY_PProject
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

def screen (d : ℕ) : Finset Site :=
  Finset.Ico (-2*(d:ℤ)) (3*d) ×ˢ Finset.Ico (-2*(d:ℤ)) (3*d)

theorem screen_near (e : kap d J (tcells d J) X ≠ 0)
    {x y : Site} {j : ℤ} (hx : (x,j) ∈ X) (k : closeSite y x) :
    winS d y := by
  have b : ∀ z ∈ tcells d J, (-(d:ℤ) ≤ z.1.1 ∧ z.1.1 ≤ d) ∧
      (-(d:ℤ) ≤ z.1.2 ∧ z.1.2 ≤ d) := by
    intro z hz
    have t := FH.PA.mem_dom.mp (Finset.mem_product.mp hz).1
    omega
  have v := FH.R4.near b e hx
  obtain ⟨l,r⟩ := And.intro (abs_le.mp k.1) (abs_le.mp k.2)
  unfold winS
  simp only at v
  omega

theorem raw_point (a : Pointed X (rawE d J ts ev p i)) :
    ∃ u ∈ (ev i).units, ∃ j : ℤ, ((shU d p u).x,j) ∈ X := by
  obtain ⟨u,hu,k⟩ := a
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hu).1
  exact ⟨v,hv,k⟩

theorem win_move {e : FreeEvent} (h : okT d e)
    (a : ∀ u ∈ (FH.KG.shE x e).units, winS d u.x) :
    (FH.KG.shE x e).ok (screen d) := by
  have b : ∀ u ∈ (FH.KG.shE x e).units, u.x ∈ screen d :=
    fun u hu => Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨(a u hu).1,(a u hu).2.1⟩,
      Finset.mem_Ico.mpr (a u hu).2.2⟩
  cases e with
  | pin _ _ _ => exact ⟨b _ (List.mem_cons_self ..),h.2⟩
  | move _ _ _ _ _ _ => exact ⟨b _ (List.mem_cons_self ..),b _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),h.2⟩

theorem raw_full (e : kap d J (tcells d J) X ≠ 0)
    (D : Dt d J w ts ev) (a : Pointed X (rawE d J ts ev p i)) :
    ∃ f : FreeEvent, f.ok (screen d) ∧
      rawE d J ts ev p i = ⟨(rawE d J ts ev p i).t,f.units,f.isPin⟩ := by
  obtain ⟨u,m,j,r⟩ := raw_point a
  let o : Site := (p.1*d,p.2.1*d)
  have y : (FH.KG.shE o (ev i)).units = (ev i).units.map (shU d p) := FH.KG.units_sh _ _
  have h : ∀ u ∈ (FH.KG.shE o (ev i)).units, winS d u.x := fun v hv =>
    screen_near e r (units_close (by rw [y];exact List.mem_map.mpr ⟨u,m,rfl⟩) hv)
  refine ⟨_,win_move (D.ok i) h,?_⟩
  have k : ((ev i).units.map (shU d p)).filter (fun u => decide (winS d u.x)) =
      (FH.KG.shE o (ev i)).units := by
    rw [←y]
    exact List.filter_eq_self.mpr fun u hu => decide_eq_true (h u hu)
  simp only [rawE,k,FH.KG.pin_sh]

#print axioms raw_full
end FH.CY
