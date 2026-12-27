/-
Recover the discrete variables used to sum over cores. Only the two end words are charged to the area bound.
-/
import FH.C8_Move
import FH.C8_Split
import FH.KG_Shift
import FH.HX_WY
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
variable {S : State} {lam : Record} {W : ℝ → Word}

abbrev Code := Σ n, Fin n → FreeEvent
def code (d : CoreDatum) : Code := ⟨d.n, moves d⟩
def dataOf (Qc : Box) (c : Code) (w : Word × Word) : CoreDatum :=
  let a := fun i => (readHop Qc (c.2 i)).getD (⟨(0,0),.e,.e⟩, ⟨(0,0),.e,.e⟩, .tlo)
  ⟨w.1,w.2,c.1,fun i => (a i).1,fun i => (a i).2.1,fun i => (a i).2.2⟩

theorem data_read (hd : CoreDatum.Ok Qc d) : dataOf Qc (code d) (d.wlo,d.whi) = d := by
  simp only [dataOf,code,moves,fun i => (at_cross hd i).decode,Option.getD_some]

theorem hv_core (hd : CoreDatum.Ok Qc d) (h : WellFormed Qc (d.rcd ts)) :
    hv Qc (lst ts (moves d)) = (d.rcd ts).acts := by
  rw [hv, lst, List.ofFn_eq_map, List.flatMap_map]
  have eq : (fun i => hv1 Qc (ts i, moves d i)) =
      fun i => [elm (ts i) (d.inn i) (d.f i)] :=
    funext fun i => (at_cross hd i).half (times h i)
  rw [eq]
  change _ = List.ofFn fun i => elm (ts i) (d.inn i) (d.f i)
  rw [List.ofFn_eq_map]
  induction List.finRange d.n with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem z_core (hP : PotOk S.P S.Φ) (hd : CoreDatum.Ok Qc d) (h : WellFormed Qc (d.rcd ts))
    (ha : ∀ a ∈ lam.acts, ¬ inB Qc a)
    (lo : ∀ x ∈ Qc.sites, W Qc.t0 x = d.wlo x) (hi : ∀ x ∈ Qc.sites, W Qc.t1 x = d.whi x)
    {L : List Ev} (hL : ∀ y ∈ L, ¬ Kc Qc y.1 y.2) :
    Zfree S 0 .open_ Qc (endpoints W lam (lst ts (moves d) ++ L) Qc) = Zfree S 0 .open_ Qc (d.rcd ts) := by
  classical
  rw [endpoints, recP_app lam hL]
  have ea : (recP Qc lam (lst ts (moves d)) (W Qc.t0) (W Qc.t1)).acts = (d.rcd ts).acts := by
    have hnil : lam.acts.filter (fun a => decide (inB Qc a)) = [] :=
      List.filter_eq_nil_iff.2 (fun a m => by simpa using ha a m)
    simp only [recP,hv_core hd h,hnil,List.nil_append]
  refine zfree_congr hP _ lo hi ?_ (fun a m => (h a m).1) ?_
  · rw [ea]; exact fun a m => (h a m).1
  · intro x hx t; rw [Record.timed,Record.timed,ea]

/-- Sum over all distinct data, including arbitrarily many different outer half-labels.
The multiplicity of a fixed list of physical moves is at most 16 per site of the core. -/
theorem code_sum (Qc : Box) (F : Finset ℕ) (dat : ℕ → CoreDatum)
    (hd : ∀ i ∈ F, (dat i).Ok Qc) (hin : ∀ i ∈ F, ∀ j ∈ F, dat i = dat j → i = j)
    (p : Code → ℝ≥0∞) :
    ∑ i ∈ F, p (code (dat i)) ≤ 16 ^ Qc.sites.card * ∑' c, p c := by
  classical
  let f : F → Wd Qc.sites × Code := fun i =>
    (⟨((dat i).wlo,(dat i).whi), (hd i i.property).1⟩,code (dat i))
  have inj : Function.Injective f := by
    intro i j eq
    have h := congrArg (fun c : Wd Qc.sites × Code => dataOf Qc c.2 c.1.val) eq
    simp only [f, data_read (hd i i.property), data_read (hd j j.property)] at h
    exact Subtype.ext (hin _ i.property _ j.property h)
  have t := ENNReal.tsum_comp_le_tsum_of_injective inj fun w => p w.2
  rw [tsum_fintype,ENNReal.tsum_prod'] at t
  rw [← Finset.sum_attach]
  exact t.trans (Wd_sum _ _)
end FH.C8
#print axioms FH.C8.code_sum
