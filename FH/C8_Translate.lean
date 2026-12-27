/-
Transport the crossing measure to a translated core, including both unit labels, words, times, integrated weight and the counting of data.
-/
import FH.C8_Rep
import FH.SH_BShift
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

def plusU (z : Site) (u : Unit1) : Unit1 := ⟨R3.eAdd z u.x, u.a, u.a'⟩
def plus (z : Site) (d : CoreDatum) : CoreDatum :=
  ⟨d.wlo ∘ (R3.eAdd z).symm,d.whi ∘ (R3.eAdd z).symm,d.n,
    fun i => plusU z (d.inn i), fun i => plusU z (d.out i), d.f⟩
def plusT {n : ℕ} (j : ℤ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.addRight (fun _ => (j : ℝ))

theorem plus_inj (z : Site) : Function.Injective (plus z) := by
  refine Function.LeftInverse.injective (g := plus (-z)) ?_
  intro d
  have a : ∀ (w : Word), (w ∘ (R3.eAdd z).symm) ∘ (R3.eAdd (-z)).symm = w := by
    intro w; funext y; simp [R3.eAdd]
  have b : ∀ u, plusU (-z) (plusU z u) = u := by
    intro u; simp [plusU,R3.eAdd]
  simp only [plus,a,b]

theorem as_record (z : Site) (j : ℤ) (d : CoreDatum) (ts : Fin d.n → ℝ) :
    (plus z d).rcd (plusT j ts) = shR z j (d.rcd ts) := by
  simp only [CoreDatum.rcd,shR,List.map_ofFn]
  rfl

theorem depth (h : Tr z j Q Q') {f : Face} (hf : f.temporal = false) (x : Site) :
    faceDepth Q' f (R3.eAdd z x) 0 = faceDepth Q f x 0 := by
  cases f <;> simp [Face.temporal] at hf
  all_goals simp [faceDepth,R3.eAdd,h.x1,h.x2,h.L1,h.L2] <;> ring

theorem plus_ok (h : Tr z j Q Q') (hd : d.Ok Q) : (plus z d).Ok Q' := by
  constructor
  · intro y hy
    refine hd.1 ((R3.eAdd z).symm y) ?_
    rw [← h.mem]; simpa
  · intro i
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hd.2 i
    exact ⟨h1,(h.mem _).2 h2,mt (h.mem _).1 h3,(QG.SH.B.Shift.adj ..).2 h4,
      (depth h h1 _).trans h5,(depth h h1 _).trans h6,h7⟩

theorem plus_mass (hP : PotOk S.P S.Φ) (e1 : Even z.1) (e2 : Even z.2) (h : Tr z j Q Q')
    (d : CoreDatum) (ts : Fin d.n → ℝ) :
    mass S Q' (plus z d) (plusT j ts) = mass S Q d ts := by
  rw [mass,as_record,zfree_shift hP e1 e2 h,mass]
  rfl

theorem plus_int (hP : PotOk S.P S.Φ) (e1 : Even z.1) (e2 : Even z.2) (h : Tr z j Q Q')
    (d : CoreDatum) (A : Set (Fin d.n → ℝ)) :
    (∫⁻ ts in plusT j '' A, mass S Q' (plus z d) ts) = ∫⁻ ts in A, mass S Q d ts := by
  have hp : MeasurePreserving (plusT (n := d.n) j) volume volume :=
    measurePreserving_add_right _ (fun _ : Fin d.n => (j : ℝ))
  rw [← hp.setLIntegral_comp_emb (plusT j).measurableEmbedding]
  exact lintegral_congr (plus_mass hP e1 e2 h d)

end FH.C8
#print axioms FH.C8.plus_int
