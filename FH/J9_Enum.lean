/- All admissible discrete labels below a fixed crossing cap make up
   a finite family. Use ordinary natural indices as in the statement. -/
import FH.J9_Test
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}


def capped (B : Box) (N : ℝ) := {d : CoreDatum // d.Ok B ∧ (d.n:ℝ) ≤ N}

def encode (B : Box) (N : ℝ) (x : capped B N) :
    Wd B.sites × (Σ m : Fin (⌊N⌋₊+1), Fin m.val → Mark B) :=
  ((label x.2.1).1, ⟨⟨x.1.n,Nat.lt_succ_of_le (Nat.le_floor x.2.2)⟩,mark x.2.1⟩)

lemma finite_cap (B : Box) (N : ℝ) : Finite (capped B N) := by
  classical
  let decode : Wd B.sites × (Σ m : Fin (⌊N⌋₊+1), Fin m.val → Mark B) → Labels B :=
    fun x => (x.1,⟨x.2.1.val,x.2.2⟩)
  refine Finite.of_injective (encode B N) fun x y eq => ?_
  exact Subtype.ext (label_inj x.2.1 y.2.1 (congrArg decode eq))

def blank : CoreDatum :=
  ⟨fun _ => .e,fun _ => .e,0,Fin.elim0,Fin.elim0,Fin.elim0⟩

theorem enumerate (B : Box) (N : ℝ) :
    ∃ (F : Finset ℕ) (d : ℕ → CoreDatum),
      (∀ i ∈ F, ∀ j ∈ F, d i = d j → i = j) ∧
      (∀ i ∈ F, (d i).Ok B ∧ ((d i).n : ℝ) ≤ N) ∧
      (∀ D : CoreDatum, D.Ok B → (D.n : ℝ) ≤ N → ∃ i ∈ F, d i = D) := by
  classical
  letI := finite_cap B N
  letI := Fintype.ofFinite (capped B N)
  let m := Fintype.card (capped B N)
  let e : Fin m ≃ capped B N := (Fintype.equivFin _).symm
  let d := fun i : ℕ => if hi : i < m then (e ⟨i,hi⟩).1 else blank
  refine ⟨Finset.range m,d,?_,?_,?_⟩
  · intro i hi j hj eq
    rw [Finset.mem_range] at hi hj
    simp only [d,dif_pos hi,dif_pos hj] at eq
    exact congrArg Fin.val (e.injective (Subtype.ext eq))
  · intro i hi
    rw [Finset.mem_range] at hi
    simp only [d,dif_pos hi]
    exact (e ⟨i,hi⟩).2
  · intro D ok le
    let x : capped B N := ⟨D,ok,le⟩
    refine ⟨(e.symm x).val,Finset.mem_range.2 (e.symm x).isLt,?_⟩
    simp only [d,dif_pos (e.symm x).isLt,Fin.eta,e.apply_symm_apply]
    rfl

end FH.J9
#print axioms FH.J9.enumerate
