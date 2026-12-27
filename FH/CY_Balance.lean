/-
The only potentially different admission test is the charge test at exactly zero rate. On clean histories its net is zero.
-/
import FH.CY_Marked
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {Q : Box}
  {hor : Bool} {g g' u χ t R : ℝ} {G : Finset (MkB d J)} {e : ExB d J}
  {ω : Hs d} {h : HB d J}

variable {Ω Ω' : Pl d → ℝ → Prop} {A : Finset (MkB d J)}
  {h' : HB d J} {X Y : Finset (RC d J)} {a : ℝ × Ac d}

theorem Normal.neutral (u : Normal Ω h G) (c : Around Ω Q J)
    (dG : ∀ z ∈ G, 0 < dep Q z.cell) {z : MkB d J} (hz : z ∈ G) :
    z.src = 0 := by
  cases z with
  | ps | ed => rfl
  | un x t b b' s =>
    let z : MkB d J := .un x t b b' s
    let a : ℝ × Ac d := (t.1,.inr ([(x,b,b')],some s,decide (s ≠ 0)))
    have ha : a ∈ unB G := mem_unB.mpr ⟨z,hz,rfl⟩
    obtain ⟨_,i,v,hv,p,l⟩ := mark_at dG ha
    have k := (u.clean a (u.mark_occurs c dG ha) v hv (c _ _ p.le l (i.2 v hv) i.1)).1
    exact not_not.mp (show ¬s ≠ 0 from k)

theorem Normal.kin (u : Normal Ω h G) (c : Around Ω Q J) (A : Finset (MkB d J)) :
    Kin Q J (extC Q h.1 A).1 (extC Q h.1 A).2.1 h.1 := by
  refine ⟨fun i x p y a => u.cons i x p y (c _ _ (h.2.tm i).1.le (h.2.tm i).2 a.1 a.2),
    fun x hx => by simp [extC,hx],fun x hx => u.seam x (c _ _ le_rfl dpos hx.1 hx.2)⟩

theorem Normal.net (u : Normal Ω h G) (Q : CbB d J) (c : Around Ω Q.1 J)
    (dG : ∀ z ∈ G, 0 < dep Q.1 z.cell) (b : BalB G) (A : Finset (MkB d J)) :
    netCount Q.1 (rcB Q.1 (extC Q.1 h.1 A)) = 0 := by
  have eq : acs (extC Q.1 h.1 A).2.2.1 = (acs h.1).filter fun a => ¬ inA Q.1 J a := acs_mkH' _ _
  have hd : 2 ≤ d := by
    have e : (2:ℝ) ≤ d := by linarith [Q.2.2.1,Q.2.2.2.1]
    exact_mod_cast e
  have h1 : Q.1.L1 ≤ d := by have ht := Q.2.2.2.2.2;omega
  have h2 : Q.1.L2 ≤ d := by rw [←Q.2.1.2.1];exact h1
  rw [net_eq (cb_len Q) h1 h2 hd h.2 (u.kin c A) eq]
  have e := ((u.marked c dG).map (fun a => dnA a.2)).sum_eq
  rw [sum_acs,unB_sum,b.bal,Finset.sum_eq_zero (fun z hz => u.neutral c dG hz)] at e
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) e
  simp only [decide_eq_true_eq]
  by_cases hi : inA Q.1 J (h.1.2 i,h.1.1.2.2 i)
  · obtain ⟨v,hv⟩ := units_exist (h.2.gd i)
    have k := (u.clean _ (mem_acs'.mpr ⟨i,rfl⟩) v hv
      (c _ _ (h.2.tm i).1.le (h.2.tm i).2 (hi.2 v hv) hi.1)).1
    by_cases mk : isMk (h.1.1.2.2 i) = true
    · simp [hi,mk]
    simp [hi,mk,ordinary_zero (h.2.gd i) k mk]
  simp [hi]

#print axioms Normal.net
end FH.CY
