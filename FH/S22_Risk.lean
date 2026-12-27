import FH.S22_Actual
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
variable {ph : Phase} {X₀ v₀ : V3} {u ξ ρ η : ℝ} {W₀ : FH.QG.SH.Avg.Patch} {tile : Tile}
variable {τ : ℝ} {Y : Fixd} {P : Params}
variable {f : Flag}

def Away (rk : RankRule) (c : Case) (w : Wit) (f : Flag) (n : ℕ)
    (ξ η A ε : ℝ) (fl : FreeList) :=
  Guard c w ξ η A ε fl → V22.high rk c w f n fl ≤ er (1/16)

theorem away (h : Sample rk c w) (hm : FH.U.MeasOk rk)
    (v : w.EC rk c f.cnd (masked rk c w ξ η A ε n) ≤ er (1/1024)) :
    Risk h.mean (Away rk c w f n ξ η A ε) (1/32) := by
  let g := fun fl => f.cnd.avg (masked rk c w ξ η A ε n (w.h fl))
  have m : FM g := EC_FM (mask_jm hm c w ξ η A ε n) w f.cnd
  have x : h.mean.E g ≤ er (1/1024) := by rw [h.eq];exact v
  refine ⟨by norm_num,fun fl => er 16 * g fl,fun k ev => measurable_const.mul (m k ev),?_,?_⟩
  · intro fl _
    split
    · simp
    rename_i z
    unfold Away at z
    push Not at z
    obtain ⟨a,b⟩ := z
    have e : g fl = V22.high rk c w f n fl := by
      refine congrArg f.cnd.avg (funext fun V => ?_)
      exact if_pos a
    dsimp only
    rw [e,ENNReal.ofReal_one]
    refine le_trans ?_ (mul_le_mul_left' b.le _)
    rw [←ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h.mean.smul]
  refine (mul_le_mul_left' x _).trans ?_
  rw [←ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

#print axioms away
end FH.S22
