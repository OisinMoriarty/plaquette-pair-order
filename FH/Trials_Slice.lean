/-
The contribution to an inner record from one event of the ambient history.
The exterior filter acts on whole events, before any endpoint is projected.
-/
import FH.Trials_Arc
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}
open FH.RiskH.Translate FH.HX.Sh
variable {Q : Box} {z : Site} {j : ℤ}
variable {A : ℝ × Ac d} {u : Pl d × Letter × Letter} {x₀ y₀ : Site}

def which (Q : Box) (d : ℕ) [NeZero d] (u : Pl d) :=
  Q.sites.toList.filter fun x => decide (tp d x = u)

abbrev farEnd (Q : Box) (L : List (Pl d × Letter × Letter)) (x : Site) : Prop :=
  x ∉ Q.sites ∧ ∃ v ∈ L, v.1 = tp d x ∧ ¬ inS Q v.1

def half (t : ℝ) (x : Site) (α α' : Letter) (f : Face) : Action :=
  ⟨t,⟨x,α,α'⟩,f,faceFoot f x t,.half⟩

def emit (Q : Box) (L : List (Pl d × Letter × Letter)) (t : ℝ)
    (u : Pl d × Letter × Letter) (x : Site) : List Action :=
  let mk := half t x u.2.1 u.2.2
  if farEnd Q L (x.1-1,x.2) then [mk .x1lo] else
  if farEnd Q L (x.1+1,x.2) then [mk .x1hi] else
  if farEnd Q L (x.1,x.2-1) then [mk .x2lo] else
  if farEnd Q L (x.1,x.2+1) then [mk .x2hi] else []

def outsidePart (Q : Box) (J : ℕ) (A : ℝ × Ac d) : List Action :=
  if inT Q J A.1 ∧ isMk A.2 = false then
    (uo A.2).flatMap fun u =>
      (which Q d u.1).flatMap (emit Q (uo A.2) (locClock Q J A.1) u)
  else []

def slip (Q : Box) (J : ℕ) (A : ℝ × Ac d) : List Action :=
  if ¬ inA Q J A then outsidePart Q J A else []

omit [NeZero J] in
theorem record_flat (Q : Box) (e : ExB d J) :
    (rcB Q e).acts = (acs e.2.2.1).flatMap (outsidePart Q J) := by
  simp only [rcB,recT]
  apply congrArg (fun f : ℝ × Ac d → List Action => (acs e.2.2.1).flatMap f)
  funext a
  unfold outsidePart which emit locClock farEnd half
  rfl

theorem slips (Q : Box) (ω : Hs d) (G : Finset (MkB d J)) :
    (rcB Q (extC Q ω G)).acts = (acs ω).flatMap (slip Q J) := by
  rw [record_flat]
  simp only [extC,acs_mkH']
  induction acs ω with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : inA Q J a <;> simp only [List.filter_cons,ha,not_true_eq_false,not_false_eq_true,decide_true,
      decide_false,Bool.false_eq_true,if_false,if_true,List.flatMap_cons,slip,ih,List.nil_append]

theorem slip_mark (Q : Box) (ha : A ∈ unB G) : slip Q J A = [] := by
  obtain ⟨u,_,he⟩ := mem_unB.mp ha
  have hm : isMk A.2 = true := by
    cases u with
    | ed | ps => contradiction
    | un x t a b s => cases he; rfl
  simp [slip,outsidePart,hm]

theorem slip_ext (hn : Nest V.1 Q) (hp : Periodic d J z j) (hr : Rok V.1 e)
    (ha : A ∈ acs e.2.2.1) : slip (shift z j Q) J A = [] := by
  unfold slip outsidePart
  split_ifs with h₀ h₁
  all_goals try rfl
  have ho : ∃ v ∈ uo A.2, ¬ inS V.1 v.1 := by
    by_contra h
    push_neg at h
    exact hr.out A ha ⟨hn.tsub hp h₁.1,h⟩
  obtain ⟨i,he⟩ := mem_acs'.mp ha
  have hg : gd A.2 := he ▸ hr.can.gd i
  refine List.flatMap_eq_nil_iff.mpr fun u hu => List.flatMap_eq_nil_iff.mpr fun v hv => ?_
  obtain ⟨hv,hv'⟩ := List.mem_filter.mp hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ((Translate.sites z j Q) ▸ Finset.mem_toList.mp hv)
  have hu' : tp d x = u.1 := (hp.spatial x).symm.trans (of_decide_eq_true hv')
  have hx' := hn.nbr x hx
  have no (y : Site) (h₁ : |y.1-x.1| ≤ 1) (h₂ : |y.2-x.2| ≤ 1) :
      ¬ other V.1 A.2 y := fun h => h.1 (hx' y h₁ h₂)
  have hi : (tp d x,u.2.1,u.2.2) ∈ uo A.2 := by rw [hu'];exact hu
  rcases (crossing_neighbor hg (hn.sub hx) hi ho).2 with h|h|h|h
  all_goals exact False.elim (no _ (by simp) (by simp) h)
end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.slips
#print axioms FH.RiskH.Tests.slip_ext

