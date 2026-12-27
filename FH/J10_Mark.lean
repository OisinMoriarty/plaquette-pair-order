/- Recover both half moves from an actual crossing, including the
   orientation-dependent interchange of letters on low faces. -/
import FH.J9_Exposure
import FH.R7_Word
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J10
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.J9
variable {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}


def Legal (B : Box) (i o : Unit1) (f : Face) : Prop :=
  f.temporal = false ∧ i.x ∈ B.sites ∧ o.x ∉ B.sites ∧ adjacent i.x o.x ∧
    faceDepth B f i.x 0 = 0 ∧ faceDepth B f o.x 0 = -1 ∧
    ordMove i.a o.a i.a' o.a' = true

def half (t : ℝ) (i : Unit1) (f : Face) : Action :=
  ⟨t,i,f,faceFoot f i.x t,.half⟩

lemma outward {x : Site} {h : Bool} {a b aa bb : Letter}
    (hs : x ∈ B.sites) (hn : nbr x h ∉ B.sites) (m : ordMove a b aa bb = true) :
    Legal B ⟨x,a,aa⟩ ⟨nbr x h,b,bb⟩ (if h then .x1hi else .x2hi) := by
  refine ⟨by cases h <;> rfl,hs,hn,?_,?_,?_,m⟩
  · cases h <;> simp [adjacent,nbr]
  · simp only [mem_s] at hs hn
    cases h <;> simp [nbr] at hn <;> simp [faceDepth] <;> exact_mod_cast (by omega)
  · simp only [mem_s] at hs hn
    cases h <;> simp [nbr] at hn <;> simp [faceDepth,nbr] <;> exact_mod_cast (by omega)

lemma inward {x : Site} {h : Bool} {a b aa bb : Letter}
    (hs : x ∉ B.sites) (hn : nbr x h ∈ B.sites) (m : ordMove a b aa bb = true) :
    Legal B ⟨nbr x h,b,bb⟩ ⟨x,a,aa⟩ (if h then .x1lo else .x2lo) := by
  refine ⟨by cases h <;> rfl,hn,hs,?_,?_,?_,by change ordMove b a bb aa = _; rwa [R7.ord_symm]⟩
  · cases h <;> simp [adjacent,nbr]
  · simp only [mem_s] at hs hn
    cases h <;> simp [nbr] at hn <;> simp [faceDepth,nbr] <;> exact_mod_cast (by omega)
  · simp only [mem_s] at hs hn
    cases h <;> simp [nbr] at hn <;> simp [faceDepth] <;> exact_mod_cast (by omega)

lemma mark_one {y : Ev} (hc : Kc B y.1 y.2) (ok : y.2.ok Q.sites) :
    ∃ i o f, Legal B i o f ∧ J9.step i o f = y.2 ∧ hv1 B y = [half y.1 i f] := by
  rcases y with ⟨t,e⟩
  obtain ⟨ht,x,h,a,b,aa,bb,he,hn⟩ := hc.cross
  dsimp only at he
  subst e
  by_cases hs : x ∈ B.sites
  · have no : nbr x h ∉ B.sites := fun ho => hn ⟨fun _ => ho,fun _ => hs⟩
    refine ⟨_,_,_,outward hs no ok.2.2, by cases h <;> rfl,?_⟩
    simp only [hv1,if_pos ht,if_pos (And.intro hs no)]
    rfl
  · have yes : nbr x h ∈ B.sites := by
      by_contra hno
      exact hn ⟨fun i => (hs i).elim,fun i => (hno i).elim⟩
    refine ⟨_,_,_,inward hs yes ok.2.2, by cases h <;> rfl,?_⟩
    simp only [hv1,if_pos ht,if_neg (show ¬ (x ∈ B.sites ∧ nbr x h ∉ B.sites) from fun h' => hs h'.1),if_pos (And.intro hs yes)]
    rfl

end FH.J10
#print axioms FH.J10.mark_one
