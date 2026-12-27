/-
Reflection of an unobserved transfer operator. Almost every free path avoids the prescribed and integer times.
-/
import FH.DT_MirrorTimes
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Mirror
open Classical FH.F4 FH.BR Transfer Temporal
variable {Q B : Box} {P : Params} {Φ : FHG.MPot} {ε : ℝ} {X : Finset Cell}
variable {s t r : ℝ} {j : ℤ} {a : Site} {h h' : History} {L : List Ev} {l π : List Timed} {w v : Word}


theorem integral_le {G H : Integrand} (hm : MM H) (j : ℤ) {S : Set ℝ} (hs : S.Countable)
    (p : ∀ L : List Ev, Srt L → (∀ e ∈ L, e.1 ∉ S) → G L ≤ H (turn j L)) :
    J s t G ≤ J ((j:ℝ)-t) ((j:ℝ)-s) H := by
  unfold J
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← (flipEv n).tsum_eq (fun ev => ∫⁻ ts in Sx ((j:ℝ)-t) ((j:ℝ)-s) n, H (ms ts ev))]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← (preserving s t j n).lintegral_comp (hm n (flipEv n ev))]
  apply lintegral_mono_ae
  apply (ae_restrict_iff' (Sx_meas _ _ n)).2
  filter_upwards [ne_ae' hs] with ts h ht
  rw [ms_list,ms_list]
  change G (lst ts ev) ≤ H (lst (flipTs j ts) (flipEv n ev))
  rw [reindex]
  refine p _ (srt_ofFn _ ht.1) ?_
  intro e he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.1 he
  exact h i

theorem transpose (hΦ : FHGR.U.PotOkM P.ε₀ Φ) (ch : Chron (fun Y h => Φ Y h []))
    (hπ : Side Q π) (j : ℤ) (x y : XR Q.sites) :
    observed P Φ Q π ∅ x y ≤ observed P Φ (flipBox j Q) (π.map (act j)) ∅ y x := by
  unfold observed
  rw [flip_start,flip_end]
  refine integral_le (sample_mm hΦ) j (forbidden_small π) ?_
  intro L h k
  rw [sample_list h,sample_list (turn_strict h j)]
  simpa [kept,Flags] using density_le (P:=P) hΦ.toPotOkM ch hπ h k j x y

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.transpose

