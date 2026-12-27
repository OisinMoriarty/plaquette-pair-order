/-
Every core record has a realization by full moves. For records outside the integration domain, chronological sorting and the convention for the exterior words are unnecessary.
-/
import FH.C8_Choice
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
variable {Q Qc : Box} {d : CoreDatum} {ts : Fin d.n → ℝ} {u w : Unit1} {f : Face} {t : ℝ}
variable {r : Record} {a : Action}

def swapAt (a : Action) : Unit1 := ⟨outSite a.u.x a.f,a.u.a',a.u.a⟩
def Hops (Q : Box) (d : CoreDatum) := ∀ i, Crossing Q (d.inn i) (d.out i) (d.f i)

theorem switch : ∀ a b : Letter, |b.n - a.n| = 1 → ordMove a b b a = true := by decide

theorem fill_out (ha : a ∈ r.acts) (hh : a.kind = .half) (hf : WellFormed Qc r) :
    Crossing Qc a.u (swapAt a) a.f ∧ elm a.t a.u a.f = a := by
  obtain ⟨hi,-,-,h,h'⟩ := hf a ha
  obtain ⟨hl,hd⟩ := h hh
  have k := h' (by simp [hh])
  have hfoot : faceFoot a.f a.u.x a.t = a.foot := by
    generalize a.f = f at k hl ⊢
    cases f <;> simp only [Face.temporal,faceFoot] at k hl ⊢ <;>
      first | contradiction | exact k.1.symm
  refine ⟨⟨hi,?_,?_,switch _ _ hd⟩,?_⟩
  · simp only [swapAt,Box.sites,Finset.mem_product,Finset.mem_Ico]
    generalize a.f = f at k hl ⊢
    cases f <;> simp only [Face.temporal,outSite] at k hl ⊢ <;>
      first | contradiction | (have := k.2 hh; omega)
  · simp only [swapAt]
    generalize a.f = f at hl ⊢
    cases f <;> simp only [Face.temporal,outSite,nbr,if_true,Bool.false_eq_true,if_false,Prod.ext_iff] at hl ⊢ <;>
      first | contradiction | (constructor <;> omega)
  · unfold elm; rw [hfoot, ← hh]

theorem represent (hf : WellFormed Qc r) (hh : ∀ a ∈ r.acts, a.kind = .half) :
    ∃ (d : CoreDatum) (ts : Fin d.n → ℝ), Hops Qc d ∧ d.rcd ts = r := by
  let a := r.acts.get
  let d : CoreDatum := ⟨r.wlo,r.whi,r.acts.length,fun i => (a i).u,fun i => swapAt (a i),fun i => (a i).f⟩
  have ha : ∀ i, a i ∈ r.acts := fun i => List.get_mem _ _
  have hx i := fill_out (ha i) (hh _ (ha i)) hf
  refine ⟨d,fun i => (a i).t,fun i => (hx i).1,?_⟩
  change Record.mk r.wlo r.whi (List.ofFn fun i => elm (a i).t (a i).u (a i).f) = r
  rw [show (fun i => elm (a i).t (a i).u (a i).f) = a from funext fun i => (hx i).2,show List.ofFn a = r.acts from List.ofFn_get _]

theorem choose_all (price : ∀ d : CoreDatum, (Fin d.n → ℝ) → ℝ≥0∞)
    (hf : WellFormed Qc r) (hh : ∀ a ∈ r.acts, a.kind = .half) :
    ∃ (a : CoreDatum) (t : Fin a.n → ℝ), Hops Qc a ∧ a.rcd t = r ∧
    ∀ (d : CoreDatum) (s : Fin d.n → ℝ), d.Ok Qc → StrictMono s → d.rcd s = r →
      a.Ok Qc ∧ StrictMono t ∧ price a t ≤ price d s := by
  classical
  by_cases rep : ∃ (d : CoreDatum) (s : Fin d.n → ℝ), d.Ok Qc ∧ StrictMono s ∧ d.rcd s = r
  · obtain ⟨d,s,hd,hs,rfl⟩ := rep
    obtain ⟨a,t,ha,ht,he,m⟩ := min_rep price hd hs
    exact ⟨a,t,at_cross ha,he,fun d' s' h' _ e => ⟨ha,ht,m d' s' h' e⟩⟩
  · obtain ⟨a,t,ha,ht⟩ := represent hf hh
    exact ⟨a,t,ha,ht,fun d s hd hs e => False.elim (rep ⟨d,s,hd,hs,e⟩)⟩
end FH.C8
#print axioms FH.C8.choose_all
