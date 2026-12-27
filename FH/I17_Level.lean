/- Charge all tiles of a level using the shorter of the two truncation lengths. -/
import FH.I17_Hazard
import FH.Ts17_All
import FH.P12_Tiles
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

def tall (P : Params) (D : ℝ) (j : ℕ) := min (D/2^j) (D^P.ζ)

def level (rk : RankRule) (P : Params) (W : Wit) (fl : FreeList) (j : ℕ) (V : Box) :=
  ∑ T ∈ tilesAt j, Ts17.ice P V (candRec rk (W.h fl) V) T

theorem tall_nn (P : Params) (h : 0 < D) (j : ℕ) : 0 ≤ tall P D j :=
  le_min (by positivity) (by positivity)

theorem level_nn (rk : RankRule) (P : Params) (W : Wit) (fl : FreeList)
    (j : ℕ) (h : 0 < V.s) : 0 ≤ level rk P W fl j V :=
  Finset.sum_nonneg fun _ _ => Ts17.ice_nn P h ..

theorem volume_tile (hs : 0 < V.s) (hz : 0 ≤ P.ζ) (hu : V.s ≤ D) (ht : T ∈ tilesAt j₀) :
    Ts17.size P V T ≤ tall P D j₀ * (D / 2^j₀)^2 := by
  have d := hs.trans_le hu
  unfold Ts17.size Ts17.height tall Tile.width
  rw [(mem_tilesAt.mp ht).1]
  gcongr

theorem cap_ice (hs : 0 < u) (hz : 0 ≤ P.ζ) (hu : u ≤ D) (ht : T ∈ tilesAt j₀)
    (h : R12.Env κ u (fun v => hazard rk W fl T (cand ph z₀ u v)) (er A)) :
    R12.Env κ u (fun v => let V := cand ph z₀ u v
      er (Ts17.ice P V (candRec rk (W.h fl) V) T))
      (er (tall P D j₀ * (D/2^j₀)^2 * A)) := by
  rw [ENNReal.ofReal_mul (mul_nonneg (tall_nn P (hs.trans_le hu) _) (sq_nonneg _))]
  refine env_cube (env_scalar _ h) ?_
  intro v _
  simp only [hazard,Ts17.ice]
  split
  · rw [mul_one]
    exact ENNReal.ofReal_le_ofReal (volume_tile (V:=cand ph z₀ u v) hs hz hu ht)
  simp

theorem cap_level (hs : 0 < u) (hz : 0 ≤ P.ζ) (hu : u ≤ D) (ha : 0 ≤ A)
    (h : ∀ T ∈ tilesAt j₀, R12.Env κ u (fun v => hazard rk W fl T (cand ph z₀ u v)) (er A)) :
    R12.Env κ u (fun v => er (level rk P W fl j₀ (cand ph z₀ u v)))
      (er (6*D^2*tall P D j₀ * A)) := by
  have d := hs.trans_le hu
  have t := tall_nn P d j₀
  have e : ∑ _ ∈ tilesAt j₀, tall P D j₀ * (D/2^j₀)^2 * A = 6*D^2*tall P D j₀ * A := by
    rw [R12.tile_count]
    field_simp
  rw [←e]
  refine env_cube (env_sum _ _ (fun _ _ => by positivity)
    (fun T v => let V := cand ph z₀ u v
      er (Ts17.ice P V (candRec rk (W.h fl) V) T))
    (fun T ht => cap_ice hs hz hu ht (h T ht))) ?_
  intro v _
  exact le_of_eq (ENNReal.ofReal_sum_of_nonneg
    (fun T _ => Ts17.ice_nn P (R:=cand ph z₀ u v) hs _ T))

#print axioms cap_level
end Grid
end FH.I17
