/- Encode complete records without identifying moves that induce the
   same action on the interior. -/
import FH.J8_Datum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR
local notation "er" => ENNReal.ofReal
variable {Q : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
variable {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}

open HX.Cu

abbrev Labels (Q : Box) := Wd Q.sites × (Σ n : ℕ, Fin n → Mark Q)

def label (h : d.Ok Q) : Labels Q :=
  (⟨(d.wlo,d.whi),h.1⟩, ⟨d.n,mark h⟩)

lemma label_inj {d' : CoreDatum} (h : d.Ok Q) (h' : d'.Ok Q) (e : label h = label h') :
    d = d' := by
  obtain ⟨w,x,n,i,o,f⟩ := d
  obtain ⟨w',x',n',i',o',f'⟩ := d'
  obtain ⟨he,hl⟩ := Prod.mk.inj e
  obtain ⟨a,b⟩ := Prod.mk.inj (congrArg Subtype.val he)
  obtain ⟨en,em⟩ := Sigma.mk.inj hl
  dsimp only at a b en
  subst n'
  have t := eq_of_heq em
  have h1 : f = f' := funext fun l => (mark_eq h h' l l (congrFun t l)).1
  have h2 : i = i' := funext fun l => (mark_eq h h' l l (congrFun t l)).2.1
  have h3 : o = o' := funext fun l => (mark_eq h h' l l (congrFun t l)).2.2
  rw [a,b,h1,h2,h3]

lemma core_times {ts : Fin d.n → ℝ} (h : WellFormed Q (d.rcd ts)) (s : StrictMono ts) :
    ts ∈ simplex Q d.n := by
  refine ⟨s,fun i => ?_⟩
  have x := h _ (List.mem_ofFn.2 ⟨i,rfl⟩)
  exact ⟨x.2.1,x.2.2.1⟩

lemma core_wall (h : d.Ok Q) {ts : Fin d.n → ℝ} (s : WellFormed Q (d.rcd ts))
    {r : ℝ} (hr : 0 ≤ r) : Unrestricted r Q (d.rcd ts) := by
  intro a ha
  have x := s a ha
  refine ⟨x.1,x.2.1,x.2.2.1,?_⟩
  simp only [CoreDatum.rcd,List.mem_ofFn] at ha
  obtain ⟨i,rfl⟩ := ha
  refine ⟨d.f i,?_⟩
  obtain ⟨hf,_,_,_,hb,_⟩ := h.2 i
  change faceDepth Q (d.f i) (d.inn i).x (ts i) ≤ r
  cases e : d.f i <;> rw [e] at hb hf <;> first | exact hb.le.trans hr | contradiction

end FH.J8
#print axioms FH.J8.label_inj
