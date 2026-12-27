/- Countably many additional temporal cuts may be used at a fixed
   placement without changing the estimated mass. -/
import FH.J24_Wall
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


open FH.HX.Sh (ne_ae' Sx_meas)

def Good (Q : Box) (lam : Record) (ℓ : List Ev) : Prop :=
  Srt ℓ ∧ Moves Q ℓ ∧ ∃ w, run (parent lam ℓ) lam.wlo = some w

def Avoid (A : Set ℝ) (ℓ : List Ev) : Prop := ∀ y ∈ ℓ, y.1 ∉ A

lemma Good.use (ok : Good Q lam ℓ) (B : Box) (hn : ∀ y ∈ ℓ, y.1 ≠ B.t1) :
    Allowed Q B lam ℓ := ⟨ok.1,ok.2.1,hn,ok.2.2⟩

lemma mono {f g : List Ev → ℝ≥0∞} {F : Set ℝ} (hF : F.Countable)
    (h : ∀ ℓ, Good Q lam ℓ → Avoid F ℓ → f ℓ ≤ g ℓ) :
    hist S b Q lam f ≤ hist S b Q lam g := by
  unfold hist FHG.kernelF
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
    lintegral_mono_ae ((ae_restrict_iff' (Sx_meas Q.t0 Q.t1 n)).mpr ?_)
  filter_upwards [ne_ae' (l:=n) hF,ne_ae' (l:=n) (Set.countable_singleton Q.t1)] with ts he hn ht
  by_cases u : weight S.P 0 b (PhiOn S.Φ Q .open_) Q lam.wlo lam.whi lam.timed ts ev = 0
  · simp [u]
  have ok := allowed_ae Q ht.1 (fun i => hn i) u
  exact mul_le_mul_left' (h _ ⟨ok.1,ok.2.1,ok.2.2.2⟩
    ((lst_forall (p := fun y => y.1 ∉ F)).mpr he)) _

end FH.J24
#print axioms FH.J24.mono
