import FH.S22_Prism
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
theorem reading (H : Observer) (o : Fin 3) (p : Pos)
    (hd : 0 < d) (a : ℕ) (hb : 0 < b) (fl : FreeList) :
    bulk H o d a b fl p = (d:ℝ)⁻¹ * H.J o (prism o p hd a hb) fl := by
  simp only [bulk,rawHard,mix_eval,Pi.smul_apply,smul_eq_mul,plate,turn_roll,
    ←slide_roll,turn,slide_apply]
  congr 1
  fin_cases o
  · change roll X d (plate a b (hard H 0)) fl _ = _
    rw [grid_eval,hard_total _ _ _ _ _ _ hb]
    rfl
  · change roll Y d (roll X a (roll Z b (hard H 1))) fl _ = _
    rw [roll_comm Y X,←plate,grid_eval,hard_total _ _ _ _ _ _ hb]
    rfl
  · change roll Z d (roll Y a (roll X b (hard H 2))) fl _ = _
    rw [roll_comm Y X,roll_comm Z X,roll_comm Z Y,←plate,grid_eval,hard_total _ _ _ _ _ _ hd]
    rfl

#print axioms reading
end FH.S22
