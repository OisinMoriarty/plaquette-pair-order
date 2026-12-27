/-
FH.Ts17_Join. Integrate the four bounds on the same witness and candidate law. No independence of the four events is used.
-/
import FH.Ts17_Meas
import FH.Ts17_Pair
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {X : Fixd} {Df0 Cb CA q c₀ κ₀ : ℝ}
    {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.Sv17 (cutoff)
variable {c : Case} {w : Wit} {r : Cnd} {ε : ℝ}

theorem join (hm : K.RkM rk) (p : 0 < cutoff c) (hΦ : U.PotOkM c.P.ε₀ c.Φ) (he : FM w.ev)
    (pos : 0 < ε) (a : Pair rk c w r (ε/4))
    (b : w.EC rk c r (last rk c) ≤ er (ε/4)) (d : w.EC rk c r (calm rk c) ≤ er (ε/4)) :
    w.EC rk c r (Sv17.last rk c) ≤ er ε := by
  have m := K.measOk_of hm
  have u : JM (large rk c) := fun Q lam G k ev ph x =>
    measurable_const.mul (m.tr c 1 Q lam G k ev ph x)
  have v : JM (fine rk c) := fun Q lam G k ev ph x =>
    measurable_const.mul (m.tr c _ Q lam G k ev ph x)
  have h := last_meas hm c
  refine le_trans (EC_mono (ψ:=fun z R => large rk c z R +
      (fine rk c z R + (last rk c z R + calm rk c z R))) c w r
        (fun fl R => split_test p rk (w.h fl) R)) ?_
  rw [U.EC_add m c w hΦ he r u,U.EC_add m c w hΦ he r v,U.EC_add m c w hΦ he r h]
  refine (add_le_add a.1 (add_le_add a.2 (add_le_add b d))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

#print axioms join
end FH.Ts17
