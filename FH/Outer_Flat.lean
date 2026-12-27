/-
No ordinary history, even one whose run is allowed to fail, can show
three different site counts in a single cell with identity units alone.
This tests the convention wordAt falls back to w on an illegal prefix.
-/
import FH.R6_Pref
import FH.B_Work
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Outer
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {x : Pl d} {Q : Box}

open FH.Fin FH.B

variable {z : Cell} {X : Finset Cell} {h : History} {ω : HB d J}

def Flat (ω : Hs d) (z : Cell) : Prop :=
  ∀ t ∈ cellTime z.2, ∀ a, (t,a) ∈ acs ω →
    ∀ v ∈ uo a, v.1 = tp d z.1 → v.2.1 = v.2.2

omit [NeZero J] in
theorem shown_flat (S : Shw X h ω) (hz : z ∈ X) (H : Flat ω.1 z) :
    ∀ b ∈ h.acts, b.t ∈ cellTime z.2 → siteDn z.1 b = 0 := by
  intro b hb ht
  have hu : ∀ u ∈ b.us, (if u.x = z.1 then u.dn else 0) = 0 := by
    intro u hu
    split
    · rename_i he
      have eq : ⌊b.t⌋ = z.2 := Int.floor_eq_iff.mpr ht
      let v := (tp d u.x,u.a,u.a')
      have hv : seen d X h b.t v := ⟨b,hb,rfl,u,hu,by rw [eq,he]; exact hz,rfl⟩
      have hvx : v.1 = tp d z.1 := congrArg (tp d) he
      have ha : ∃ a, v ∈ uo a ∧ Occ X h b.t a := by
        by_cases hx : ∃ e : EvT d, isEv X h b.t e
        · obtain ⟨e,E⟩ := hx
          exact ⟨Sum.inl e,(E.1 v).2 hv,E⟩
        · exact ⟨Sum.inr ([v],some 0,false),by simp [uo],hx,v,hv,rfl⟩
      obtain ⟨a,hv',ha'⟩ := ha
      have hm := ((S z hz b.t ht).2 a ⟨v,hv',hvx⟩).2 ha'
      have e : u.a = u.a' := H b.t ht a hm v hv' hvx
      simp [Unit1.dn,e]
    · rfl
  unfold siteDn
  rw [List.sum_eq_zero]
  intro n hn
  obtain ⟨u,hum,rfl⟩ := List.mem_map.1 hn
  exact hu u hum

def val (h : History) (x : Site) (t : ℝ) : ℤ :=
  (h.w x).n + (h.acts.map fun a => if a.t ≤ t then siteDn x a else 0).sum

theorem possibilities (h : History) (x : Site) (t : ℝ) :
    (wordAt h.w h.acts t x).n = (h.w x).n ∨ (wordAt h.w h.acts t x).n = val h x t := by
  unfold wordAt
  cases he : run (chron (h.acts.filter (fun a => decide (a.t ≤ t)))) h.w with
  | none => exact Or.inl rfl
  | some u =>
    right
    change (u x).n = _
    rw [run_site x _ _ _ he, ((chron_perm _).map _).sum_eq]
    exact congrArg ((h.w x).n + ·) (sum_filter_list h.acts (fun a => a.t ≤ t) (siteDn x))

omit [NeZero J] in
theorem counts (S : Shw X h ω) (hz : z ∈ X) (H : Flat ω.1 z) :
    ∃ a b : ℤ, ∀ t ∈ cellTime z.2, (vl ω.1 (tp d z.1) t).n = a ∨
      (vl ω.1 (tp d z.1) t).n = b := by
  refine ⟨(h.w z.1).n,val h z.1 z.2,?_⟩
  intro t ht
  rw [(S z hz t ht).1]
  refine (possibilities h z.1 t).imp_right (fun e => e.trans ?_)
  unfold val
  congr 2
  refine List.map_congr_left (fun a ha => ?_)
  by_cases haj : a.t ≤ (z.2:ℝ)
  · rw [if_pos haj,if_pos (haj.trans ht.1)]
  rw [if_neg haj]
  split
  · rename_i hat
    exact shown_flat S hz H a ha ⟨(lt_of_not_ge haj).le,hat.trans_lt ht.2⟩
  · rfl

omit [NeZero J] in
theorem no_show (hz : z ∈ X) (H : Flat ω.1 z)
    (E : ∃ t ∈ cellTime z.2, vl ω.1 (tp d z.1) t = .e)
    (C : ∃ t ∈ cellTime z.2, vl ω.1 (tp d z.1) t = .c)
    (D : ∃ t ∈ cellTime z.2, vl ω.1 (tp d z.1) t = .d) : ¬ Shw X h ω := by
  intro S
  obtain ⟨a,b,L⟩ := counts S hz H
  obtain ⟨t0,h0,e⟩ := E
  obtain ⟨t1,h1,c⟩ := C
  obtain ⟨t2,h2,u⟩ := D
  have E' := L t0 h0
  have C' := L t1 h1
  have D' := L t2 h2
  simp only [e,c,u,Letter.n] at E' C' D'
  omega
end FH.RiskH.Outer
#print axioms FH.RiskH.Outer.no_show
