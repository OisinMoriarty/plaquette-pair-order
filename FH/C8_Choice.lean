/-
For a fixed inner record, select the worst compatible full crossing list. This handles both alternatives for the outer letters of a move without charging any multiplicity per crossing.
-/
import FH.C8_Outer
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

def outSite (x : Site) : Face → Site
  | .x1lo => (x.1-1,x.2)
  | .x2lo => (x.1,x.2-1)
  | .x1hi => (x.1+1,x.2)
  | _ => (x.1,x.2+1)

theorem Crossing.site (h : Crossing Qc u w f) : w.x = outSite u.x f := by
  have k := h.pos
  cases f <;> simp only [nbr,if_true,Bool.false_eq_true,if_false,Prod.ext_iff] at k <;>
    first | contradiction | (simp only [outSite, Prod.ext_iff]; constructor <;> omega)

def labels (d : CoreDatum) (p : Fin d.n → Letter × Letter) : CoreDatum :=
  {d with out := fun i => ⟨outSite (d.inn i).x (d.f i),(p i).1,(p i).2⟩}

theorem same (hd : d.Ok Qc) :
    labels d (fun i => ((d.out i).a,(d.out i).a')) = d := by
  have e : (fun i => outSite (d.inn i).x (d.f i)) = fun i => (d.out i).x :=
    funext (fun i => (at_cross hd i).site.symm)
  simp only [labels,fun i => congrFun e i]

theorem vary {d' : CoreDatum} {ts' : Fin d'.n → ℝ}
    (hd' : d'.Ok Qc) (h : d'.rcd ts' = d.rcd ts) :
    ∃ p, (⟨d',ts'⟩ : Σ a : CoreDatum, Fin a.n → ℝ) = ⟨labels d p,ts⟩ := by
  obtain ⟨a,b,n,m,o,f⟩ := d
  obtain ⟨a',b',n',m',o',f'⟩ := d'
  change (Fin n → ℝ) at ts
  change (Fin n' → ℝ) at ts'
  simp only [CoreDatum.rcd,Record.mk.injEq] at h
  obtain ⟨rfl,rfl,h⟩ := h
  have he := congrArg List.length h
  simp only [List.length_ofFn] at he
  subst n'
  have he := List.ofFn_inj.1 h
  have key i := congrFun he i
  have h1 : ts' = ts := funext fun i => congrArg Action.t (key i)
  have h2 : m' = m := funext fun i => congrArg Action.u (key i)
  have h3 : f' = f := funext fun i => congrArg Action.f (key i)
  subst ts'; subst m'; subst f'
  refine ⟨fun i => ((o' i).a,(o' i).a'), ?_⟩
  have hs : labels ⟨a',b',n,m,o',f⟩ (fun i => ((o' i).a,(o' i).a')) =
      (⟨a',b',n,m,o',f⟩ : CoreDatum) := same hd'
  exact Sigma.ext hs.symm (HEq.rfl)

theorem min_rep (price : ∀ d : CoreDatum, (Fin d.n → ℝ) → ℝ≥0∞)
    (hd : d.Ok Qc) (hm : StrictMono ts) :
    ∃ (a : CoreDatum) (t : Fin a.n → ℝ), a.Ok Qc ∧ StrictMono t ∧ a.rcd t = d.rcd ts ∧
    ∀ (d' : CoreDatum) (s : Fin d'.n → ℝ), d'.Ok Qc → d'.rcd s = d.rcd ts → price a t ≤ price d' s := by
  classical
  let E := Finset.univ.filter fun p => (labels d p).Ok Qc
  have ne : E.Nonempty := ⟨_,Finset.mem_filter.2 ⟨Finset.mem_univ _,by rw [same hd]; exact hd⟩⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image E (fun p => price (labels d p) ts) ne
  refine ⟨labels d p,ts,(Finset.mem_filter.1 hp).2,hm,rfl,?_⟩
  intro d' s hd' h'
  obtain ⟨q,e⟩ := vary hd' h'
  have hq : (labels d q).Ok Qc := by rw [← show d' = labels d q from congrArg Sigma.fst e]; exact hd'
  exact le_trans (hmin q (Finset.mem_filter.2 ⟨Finset.mem_univ _,hq⟩))
    (ge_of_eq (congrArg (fun y : Σ a : CoreDatum, Fin a.n → ℝ => price y.1 y.2) e))
end FH.C8
#print axioms FH.C8.min_rep
