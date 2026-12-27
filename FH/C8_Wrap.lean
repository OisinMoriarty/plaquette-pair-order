/-
Glue without translating the outer walls. Translations of the virtual cell by periods act on the core variables under the integral.
-/
import FH.C8_Translate
import FH.C8_Price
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
variable {Q Q' Qc : Box} {S : State} {e : Ext} {lam : Record}
  {d : CoreDatum} {ts : Fin d.n → ℝ} {z : Site} {j : ℤ}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)} {x y L : ℝ}

theorem plus_n (hd : d.Ok Qc) (h : Tr z j Qc Q') (hw : WellFormed Qc (d.rcd ts))
    (hm : ∀ a ∈ (d.rcd ts).acts, a.kind = .half) :
    WellFormed Q' ((plus z d).rcd (plusT j ts)) := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.1 ha
  have hg := plus_ok h hd
  obtain ⟨hf,hi,ho,ha,hz,h1,hmv⟩ := hg.2 i
  have ht := times hw i
  have hb : Q'.t0 < plusT j ts i ∧ plusT j ts i < Q'.t1 := by
    rw [h.t0,h.t1]; exact ⟨add_lt_add_right ht.1 _,add_lt_add_right ht.2 _⟩
  have hm0 : elm (ts i) (d.inn i) (d.f i) ∈ (d.rcd ts).acts := List.mem_ofFn.2 ⟨i,rfl⟩
  have hdn := ((hw _ hm0).2.2.2.1 (hm _ hm0)).2
  refine ⟨hi,hb.1,hb.2,fun _ => ⟨hf,hdn⟩, fun _ => ?_⟩
  dsimp only
  generalize (plus z d).f i = f at hf hz ⊢
  cases f <;> simp only [faceDepth,Face.temporal,faceFoot,Bool.true_eq_false] at hf hz ⊢
  all_goals
    refine ⟨trivial,fun _ => ?_⟩
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith

def price (S : State) (e : Ext) (Q Q' : Box) (lam : Record) (z : Site) (j : ℤ)
    (d : CoreDatum) (ts : Fin d.n → ℝ) :=
  rest S e Q Q' lam (lst (plusT j ts) (moves (plus z d)))

theorem shifted_glue (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ)
    (e1 : Even z.1) (e2 : Even z.2) (h : Tr z j Qc Q')
    (ht : Q.t0 ≤ Q'.t0) (hu : Q'.t1 ≤ Q.t1) (hl : wordLoss Q' ≤ L)
    (hin : ∀ i ∈ F, ∀ i' ∈ F, dat i = dat i' → i = i')
    (hd : ∀ i ∈ F, (dat i).Ok Qc ∧ MeasurableSet (G i) ∧ ∀ t ∈ G i, StrictMono t ∧
      WellFormed Qc ((dat i).rcd t) ∧
      er (Real.exp x) * mass S Qc (dat i) t ≤ price S e Q Q' lam z j (dat i) t)
    (hy : lower y (∑ i ∈ F, ∫⁻ t in G i, mass S Qc (dat i) t)) :
    lower (y + x - L) (Zfree S 0 e Q lam) := by
  refine glue (dat := fun i => plus z (dat i)) (F := F)
    (G := fun i => plusT j '' (G i)) hP hM ht hu hl
    (fun i hi k hk h' => hin i hi k hk (plus_inj z h')) ?_ ?_
  · intro i hi
    obtain ⟨d0,m,k⟩ := hd i hi
    refine ⟨plus_ok h d0, (plusT j).measurableSet_image.mpr m, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨mono,wf,hx⟩ := k t ht
    refine ⟨mono.add_const (j:ℝ),plus_n d0 h wf (X.rcd_half _ _),?_⟩
    rw [plus_mass hP e1 e2 h]
    exact hx
  · convert hy using 1
    exact Finset.sum_congr rfl fun i _ => plus_int hP e1 e2 h (dat i) (G i)
end FH.C8
#print axioms FH.C8.shifted_glue
