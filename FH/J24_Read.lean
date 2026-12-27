/- Translation and score discrepancies in a common normalization. -/
import FH.J24_Bonds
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


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}


def gap (P : Params) (E G : Patch) (lam : Record) (V : Box) (ℓ : List Ev) :=
  er |face P V lam ℓ E - face P V lam ℓ G|

def Diff (S : State) (b : V3_D) (Q : Box) (lam : Record)
    (k cp : ℕ) (o : Site) (E G : Patch) (X : ℝ) : Prop :=
  J12.Cost S b Q lam
    (fun i t => gap S.P E G lam (plot Q k cp o i t)) (er X)

def Near (S : State) (b : V3_D) (Q : Box) (lam : Record)
    (k cp : ℕ) (o : Site) (E : Patch) (Y : Box → Box) (N X : ℝ) : Prop :=
  J12.Cost S b Q lam (fun i t ℓ =>
    let V := plot Q k cp o i t
    er |face S.P V lam ℓ E - J11.score S.P (Y V) lam (unit E.dir) ℓ / N|) (er X)

def push (E : Patch) (N : ℝ) := {E with t := E.t+1, dt := N}
def st (E : Patch) (N y : ℝ) := tr (wt E (1+N*y))

lemma gap_meas (P : Params) (E G : Patch) (V : Box) (lam : Record) :
    Meas (gap P E G lam V) := by
  intro n ev
  exact ((face_dm P E V lam ev measurable_id).map2
    (face_dm P G V lam ev measurable_id) (fun a b => er |a-b|)).measb

lemma time_face (P : Params) (E : Patch) (V : Box) (lam : Record)
    (ℓ : List Ev) (h : E.dir = 2) :
    face P V lam ℓ E = plane P (E.sites V) lam (V.t0+E.t) ℓ := by
  simp only [face,Patch.flux,h,if_true]; rfl

lemma moving (P : Params) (E : Patch) (lam : Record) (Q : Box)
    (k cp : ℕ) (o : Site) (N : ℝ) (h : E.dir = 2) :
    Pair (fun y i t => gap P E (st E N y) lam (plot Q k cp o i t)) := by
  intro i n ev
  let R := E.sites (plot Q k cp o i 0)
  let Z := (ℝ × ℝ) × (Fin n → ℝ)
  let r := fun z : Z => z.1.2 + i.2.2.val + E.t
  let u := fun z : Z => z.1.2 + i.2.2.val + (E.t + (1+N*z.1.1))
  let T : Z → (Fin n → ℝ) := Prod.snd
  have a := plane_dm P R lam ev (T:=T) measurable_snd (r:=r) (by unfold r; fun_prop)
  have b := plane_dm P R lam ev (T:=T) measurable_snd (r:=u) (by unfold u; fun_prop)
  have k (y : ℝ) : (st E N y).dir = 2 := rfl
  simp only [gap,time_face _ _ _ _ _ h,time_face _ _ _ _ _ (k _)]
  exact (a.map2 b (fun x y => er |x-y|)).measb

end FH.J24
#print axioms FH.J24.moving
