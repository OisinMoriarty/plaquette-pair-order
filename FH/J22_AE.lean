/- Ties at the lower endpoint are negligible, independently of the
   fixed wall record and of the chosen phase. -/
import FH.J22_Spatial
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J22
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Sh (ne_ae' Sx_meas ind_meas)
open FH.K

lemma mono_ae {f g : List Ev → ℝ≥0∞} (W : Box) (q : Exact Q)
    (h : ∀ ℓ, Srt ℓ → Moves Q ℓ → J20.Valid Q.L1 ℓ → Starts W ℓ → f ℓ ≤ g ℓ) :
    hist S b Q lam f ≤ hist S b Q lam g := by
  unfold hist FHG.kernelF
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
    lintegral_mono_ae ((ae_restrict_iff' (Sx_meas Q.t0 Q.t1 n)).mpr ?_)
  filter_upwards [ne_ae' (l:=n) (Set.countable_singleton W.t0)] with ts hn ht
  by_cases u : weight S.P 0 b (PhiOn S.Φ Q .open_) Q lam.wlo lam.whi lam.timed ts ev = 0
  · simp [u]
  have l := J17.support u
  exact mul_le_mul_left' (h _ (srt_ofFn ev ht.1) (J17.legal_iff.mp l)
    (J20.valid_of q rfl ht l) ((lst_forall (p := fun y => y.1 ≠ W.t0)).mpr hn)) _

lemma price_meas (P : Params) (W B : Box) (T : Tile) (lam : Record)
    (f : ℝ → ℝ≥0∞) :
    Meas (fun ℓ => f (flux P B (J10.read W lam ℓ) T)) := by
  intro n ev
  exact (flux_dm measurable_id (constant B) (read_rm lam W ev) P T).meas
    (G := fun d _ => f d) fun _ => measurable_const

lemma bad_meas (P : Params) (W B : Box) (T : Tile) (lam : Record) :
    Meas (fun ℓ => FH.HX.Sh.ind (Bad P P.h₀ B (J10.read W lam ℓ) T)) :=
  fun _ ev => ind_meas (bad_ms measurable_id (constant B) (read_rm lam W ev) P P.h₀ T)

end FH.J22
#print axioms FH.J22.mono_ae
