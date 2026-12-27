/- Per-tile uniform placement estimate on each legal live history. -/
import FH.I17_Env
import FH.I17_Detect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
open FH.QG.SH.Gauge
namespace Grid
variable (g : Grid) {p q : Cell} {a b : ℤ} {s₀ : ℝ}
variable {A₀ : R12.Panel} {ρ : Cnd} {ph : Phase}
variable {J κ₀ A M ε : ℝ} {j₀ : ℕ}

def hazard (rk : RankRule) (W : Wit) (fl : FreeList) (T : Tile) (V : Box) : ℝ≥0∞ :=
  if Ts17.frozen V (candRec rk (W.h fl) V) T then 1 else 0

def red (g : Grid) (W : Wit) (fl : FreeList) := ink W g.n (g.cells W.Q) g.slab fl

theorem red_nn : 0 ≤ g.red W fl := Finset.sum_nonneg fun _ _ => score_nn ..

theorem hazard_cap (hJ : 0 < J) (hκ : 0 < κ₀) (hk : κ₀ ≤ κ)
    (hd : 0 < D) (hu : D ≤ J*u) (hz : 256 ≤ g.d) (hr : reach g.n ≤ g.d)
    (hw : FH.U.WitOk rk W c Cb) (hv : BP.Valid W.Q W.wall W.G fl)
    (m : ∀ v ∈ cubeS κ u, g.Margin W.Q (cand ph z₀ u v))
    (h : ∀ v, R12.Fits A₀ (cand ph z₀ u v) T)
    (hs : A₀.Sized u₀) (hg : 16*g.d ≤ u₀) :
    R12.Env κ u (fun v => hazard rk W fl T (cand ph z₀ u v))
      (er (R12.spread J κ₀ / D^3 * g.red W fl)) := by
  have a := R12.spread_pos hJ hκ
  unfold red ink
  rw [Finset.mul_sum]
  refine env_cube (env_sum _ _ (fun _ _ =>
    mul_nonneg (by positivity) (score_nn ..)) (g.signal W fl A₀ z₀ u)
    (fun p _ => g.single hJ hκ hk hd hu W fl A₀ z₀ p)) ?_
  intro v mv
  unfold hazard
  split
  case isFalse => exact zero_le _
  rename_i ice
  let p := g.pointer A₀ (cand ph z₀ u v)
  obtain ⟨hp,k⟩ := g.detect (h v) hs hg hr (m v mv) hw hv ice
  have b := Finset.single_le_sum (f := fun q => g.signal W fl A₀ z₀ u q v)
    (fun _ _ => zero_le _) hp
  refine le_trans ?_ b
  change (1:ℝ≥0∞) ≤ g.signal W fl A₀ z₀ u p v
  dsimp only [p]
  rw [signal,Set.indicator_of_mem (g.captured hz _ _ _ _ _),if_pos k]

#print axioms hazard_cap
end Grid
end FH.I17
