/- The temporal endpoint and all spatial readings are measurable in
   the free times. The temporal reading is also jointly measurable
   in the location of its plane. -/
import FH.J24_Mean
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J24
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.K

variable {Z : Type} [MeasurableSpace Z] {r : Z → ℝ} {T : Z → Fin n → ℝ}

def plane (P : Params) (R : Finset Site) (lam : Record) (t : ℝ) (ℓ : List Ev) :=
  (count R (wordAt lam.wlo (parent lam ℓ) t) : ℝ) - P.ν*R.card

lemma plane_dm (P : Params) (R : Finset Site) (lam : Record) (ev : Fin n → FreeEvent)
    (ht : Measurable T) (hr : Measurable r) :
    Dm fun z => plane P R lam (r z) (lst (T z) ev) := by
  simp only [plane,parent_eq,allActs_eq]
  exact (word_dm ht hr lam.wlo (sort_dm ht (symA lam.timed ev))).comp
    (fun w => (count R w:ℝ) - P.ν*R.card)

lemma move_dm (E : Patch) (V : Box) (f : FreeEvent) (hr : Measurable r) :
    Dm fun z => E.move V (r z, f) := by
  cases f with
  | pin => exact Dm.const _
  | move =>
    simp only [Patch.move]
    apply Dm.ite _ (.const _) (.const _)
    have mc (p : Prop) : MeasurableSet {_z : Z | p} := by by_cases h : p <;> simp [h]
    exact (measurableSet_le measurable_const hr).inter
      ((measurableSet_lt hr measurable_const).inter (mc _))

lemma face_dm (P : Params) (E : Patch) (V : Box) (lam : Record) (ev : Fin n → FreeEvent)
    (ht : Measurable T) :
    Dm fun z => face P V lam (lst (T z) ev) E := by
  by_cases h : E.dir = 2
  · simp only [face,Patch.flux,if_pos h]
    exact plane_dm P (E.sites V) lam ev ht measurable_const
  simp only [face,Patch.flux,if_neg h,lst,List.map_ofFn,List.sum_ofFn]
  exact (Dm.pi (F := fun z i => E.move V (T z i,ev i))
    fun i => move_dm E V _ ((measurable_pi_apply i).comp ht)).comp fun x => ∑ i, x i

lemma face_meas (P : Params) (E : Patch) (V : Box) (lam : Record) (g : ℝ → ℝ≥0∞) :
    Meas fun ℓ => g (face P V lam ℓ E) :=
  fun _ ev => ((face_dm P E V lam ev measurable_id).comp g).measb

end FH.J24
#print axioms FH.J24.face_meas
