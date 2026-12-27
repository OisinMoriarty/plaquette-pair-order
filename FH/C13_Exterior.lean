/-
Compare conditional potentials by reading the internal trajectory away from the boundary. Neither an exterior pin count nor a marker count appears.
-/
import FH.C13_Charge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FH.RiskC

theorem weak (p : FHGR.U.PotOkM ε Φ) : Weak ε Φ :=
  ⟨⟨p.reads,p.meas,p.empty,p.conn⟩,p.norm,p.small⟩

theorem weighted (h : Weak ε Φ) :
    ∃ B, LocalBound ε B ∧ ∀ X H mk, |Φ X H mk| ≤ B X := by
  obtain ⟨B,p,q⟩ := h.norm
  exact ⟨B,LocalBound.of_weighted (fun X => (abs_nonneg _).trans (p X ⟨fun _ => .e,[]⟩ [])) q,p⟩

def view (Φ : FHG.MPot) (e : FHG.ExtM) (H : History) (marks : FHG.Marks)
    (X : Finset Cell) := Φ X (hs e H) (FH.HX.Cu.mk e ++ marks)

theorem view_eq (Φ : FHG.MPot) (Q : Box) (e : FHG.ExtM) (H : History) (marks : FHG.Marks) :
    FHG.PhiOnM Φ Q e marks H = ∑' X, if sl Q e X then view Φ e H marks X else 0 := by
  cases e <;> unfold FHG.PhiOnM <;> exact tsum_congr fun X => by simp [sl,view,hs,FH.HX.Cu.mk]

structure Inner (Q : Box) (ext : FHG.ExtM) (H : History) : Prop where
  agree : ∀ X, Str Q X → AgreeOn X (hs ext H) H
  marks : ∀ X, Str Q X → (FH.HX.Cu.mk ext).filter (fun p => decide ((p.1,⌊p.2⌋) ∈ X)) = []

theorem Inner.read (s : Inner Q ext H) (p : Weak ε Φ) (marks : FHG.Marks) (u : Str Q X) :
    view Φ ext H marks X = Φ X H marks := by
  refine p.reads _ _ _ _ _ (s.agree X u) ?_
  rw [List.filter_append,s.marks X u,List.nil_append]

theorem sl_meets (hp : sl Q ext X) (hx : X ≠ ∅) : hits (cellsOf Q) X := by
  cases ext
  · exact inside_cell hp hx
  exact meets_cell hp

theorem sl_str (hp : sl Q ext X) (hc : FH.B.Conn X)
    (hn : X.Nonempty) (hT : ¬hits (bdC Q) X) : Str Q X := by
  obtain ⟨z,hz,cmz⟩ := sl_cells hp hn
  have off : ∀ z ∈ X, z ∉ bdC Q := fun z hx hb => hT ⟨z,hb,hx⟩
  exact cm_str (cm_all hc off hz cmz) off

theorem Delta.box (h : Delta δ Φ Ψ) (p : Weak ε Φ) (q : Weak ε Ψ)
    (s : Inner Q ext H) (hb : bdC Q ⊆ T)
    (g : ∀ X, Str Q X → ¬hits T X → Clean X H marks) :
    |FHG.PhiOnM Φ Q ext marks H - FHG.PhiOnM Ψ Q ext marks H| ≤
      (T.card:ℝ)*(ε+ε) + ((cellsOf Q).card:ℝ)*δ := by
  obtain ⟨A,hA,r⟩ := weighted p
  obtain ⟨B,hB,u⟩ := weighted q
  obtain ⟨C,hC,v⟩ := h
  rw [view_eq,view_eq]
  refine comparison hA hB hC (fun X => r X _ _) (fun X => u X _ _) ?_ ?_
  · intro X m a
    exact sl_meets m (fun hx => by subst X;simp [view,p.empty,q.empty] at a)
  intro X hx off
  rcases X.eq_empty_or_nonempty with rfl|hn
  · simpa [view,p.empty,q.empty] using hC.1 ∅
  by_cases hc : FH.B.Conn X
  · have t := sl_str hx hc hn fun ⟨z,hz,hm⟩ => off ⟨z,hb hz,hm⟩
    rw [s.read p marks t,s.read q marks t]
    exact v X H marks (g X t off)
  simpa [view,p.conn X hc,q.conn X hc] using hC.1 X

#print axioms Delta.box
end FH.C13
