/-
Locate each opposite half-action at distance one from the correct core wall. Its tangential coordinates, including time, are unchanged.
-/
import FH.C8_Panels
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}


def Outside (C : Box) (b : Action) : Prop :=
  match b.f with
  | .x1lo => b.u.x.1 = C.x1+C.L1 ∧ Between C.x2 (C.x2+C.L2) b.u.x.2
  | .x1hi => b.u.x.1+1 = C.x1 ∧ Between C.x2 (C.x2+C.L2) b.u.x.2
  | .x2lo => b.u.x.2 = C.x2+C.L2 ∧ Between C.x1 (C.x1+C.L1) b.u.x.1
  | .x2hi => b.u.x.2+1 = C.x2 ∧ Between C.x1 (C.x1+C.L1) b.u.x.1
  | _ => False

theorem out_data (hd : Hops Qc d) (hw : WellFormed Qc (d.rcd ts))
    (hb : b ∈ (outer d ts).acts) :
    Outside Qc b ∧ Qc.t0 < b.t ∧ b.t < Qc.t1 ∧ b.kind = .half ∧
      b.foot = faceFoot b.f b.u.x b.t ∧ |b.u.dn| = 1 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  have ht := times hw i
  have ha : elm (ts i) (d.inn i) (d.f i) ∈ (d.rcd ts).acts := List.mem_ofFn.mpr ⟨i,rfl⟩
  have hn := ((hw _ ha).2.2.2.1 rfl).2
  have dn := ((hd i).dual (ts i)).2.2.2.1
  refine ⟨?_,ht.1,ht.2,rfl,rfl,?_⟩
  · obtain ⟨hx,hy,hf,-⟩ := hd i
    simp only [Box.sites,mem_product,mem_Ico] at hx hy
    dsimp only [Outside,elm]
    generalize d.f i = F at hf ⊢
    cases F <;> simp [Face.opp,Between,nbr,Prod.ext_iff] at hf ⊢ <;> omega
  · exact (congrArg abs dn).trans ((abs_neg _).trans hn)

theorem locate0 {X : ℕ → ℤ} {i j n : ℕ} {x : ℤ}
    (hs : ∀ {a b}, a < b → b ≤ n → X a < X b)
    (hi : i < n) (h1 : X i ≤ x) (h2 : x < X (i+1))
    (hj : j < n) (he : x = X j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have : X (i+1) ≤ X j := by
      rcases Nat.eq_or_lt_of_le h with he|hl
      · exact (congrArg X he).le
      · exact (hs hl hj.le).le
    omega
  · exact h
  · exact False.elim ((hs h hi.le).not_ge (he ▸ h1))

theorem locate1 {X : ℕ → ℤ} {i j n : ℕ} {x : ℤ}
    (hs : ∀ {a b}, a < b → b ≤ n → X a < X b)
    (hi : i < n) (h1 : X i ≤ x) (h2 : x < X (i+1))
    (hj : j ≤ n) (he : x+1 = X j) : i+1 = j := by
  rcases lt_trichotomy (i+1) j with h|h|h
  · have := hs h hj;omega
  · exact h
  · have : X j ≤ X i := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he|hl
      · exact (congrArg X he).le
      · exact (hs hl hi.le).le
    omega

end FH.C8
#print axioms FH.C8.out_data
