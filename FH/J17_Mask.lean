/- Flag a sublist without assuming a measurable selection rule. -/
import FH.HX_WS
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J17
open FH.HX.Sh Classical
variable {E : Type} [Countable E] {n : ℕ}
  {G F : Multiset (ℝ × E) → ℝ≥0∞}


def forget (M : Multiset (ℝ × E × Bool)) := M.map fun y => (y.1,y.2.1)

def isFlag (e : E × Bool) : Prop := e.2 = true

def takeFlag (M : Multiset (ℝ × E × Bool)) :=
  forget (M.filter fun y => isFlag y.2)

lemma forget_ms (ts : Fin n → ℝ) (ev : Fin n → E × Bool) :
    forget (ms ts ev) = ms ts (Prod.fst ∘ ev) := ms_map ts ev Prod.fst

lemma flag_meas (f : MM F) (g : MM G) :
    MM fun M => F (takeFlag M) * G (forget M) := by
  have a : MM fun M => F (forget M) := by
    intro n e
    simp only [forget_ms]
    exact f n _
  have b := a.filt (p := fun _ e => isFlag e) fun e => by
    unfold isFlag
    cases h : e.2 <;> simp
  have d : MM fun M => G (forget M) := by
    intro n e
    simp only [forget_ms]
    exact g n _
  exact fun n e => (b n e).mul (d n e)

lemma mask {ts : Fin n → ℝ} {ev : Fin n → E} {L : Multiset (ℝ × E)}
    (h : StrictMono ts) (s : L ≤ ms ts ev) :
    ∃ y : Fin n → Bool, takeFlag (ms ts fun i => (ev i, y i)) = L := by
  let y : Fin n → Bool := fun i => decide ((ts i,ev i) ∈ L)
  refine ⟨y,?_⟩
  have nd : (ms ts ev).Nodup := Multiset.Nodup.of_map Prod.fst (ms_nodup.mpr h.injective)
  have sub : takeFlag (ms ts fun i => (ev i, y i)) ≤ ms ts ev := by
    have q : forget (ms ts fun i => (ev i, y i)) = ms ts ev :=
      forget_ms ts (fun i => (ev i,y i))
    exact (Multiset.map_le_map (Multiset.filter_le _ _)).trans_eq q
  refine ((Multiset.nodup_of_le sub nd).ext (Multiset.nodup_of_le s nd)).mpr fun x => ?_
  have f := Multiset.mem_of_le s (a := x)
  simp only [takeFlag,forget,Multiset.mem_map,Multiset.mem_filter,ms,Finset.mem_val,
    Finset.mem_univ,true_and,y] at f ⊢
  constructor
  · rintro ⟨z,⟨⟨i,rfl⟩,p⟩,rfl⟩
    simpa [isFlag] using p
  · intro p
    obtain ⟨i,rfl⟩ := f p
    exact ⟨_,⟨⟨i,rfl⟩,decide_eq_true p⟩,rfl⟩

end FH.J17
#print axioms FH.J17.mask
