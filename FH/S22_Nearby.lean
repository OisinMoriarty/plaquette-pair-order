import FH.S22_Space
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

theorem Within.close (h : Within R X₀ (6*u)) (e : H22.Thick Q) (hu : 0 ≤ u) :
    R22.inner Q R ⊆ FHE.Qs (12*u/Q.s) (loc3 Q X₀) := by
  intro y hy o
  have z := ext_pos e o
  have t := e.left.1
  have r := mul_le_mul_of_nonneg_left (ext_axis e o).2.1 hu
  obtain ⟨a,b⟩ := mem_inner.mp hy o
  change (low R o - low Q o) / ext Q o < y o at a
  change y o < (high R o - low Q o) / ext Q o at b
  have y' : |y o - loc3 Q X₀ o| < 6*u / ext Q o := by
    change |y o - (phys X₀ o - low Q o) / ext Q o| < _
    rw [abs_lt, ←neg_div]
    constructor
    · rw [lt_sub_iff_add_lt,←add_div]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith [(h o).1]) z.le) a
    · rw [sub_lt_iff_lt_add,←add_div]
      exact b.trans_le (div_le_div_of_nonneg_right (by linarith [(h o).2]) z.le)
  exact y'.trans_le ((div_le_div_iff₀ z t).mpr (by linarith))

def near (Q : Box) (o : Fin 3) (X₀ : V3) (u : ℝ) (hd : 0 < d) (a : ℕ) (hb : 0 < b) :=
  (R12.anchors Q o d a b).filter (fun p => Within (prism o p hd a hb) X₀ (6*u))

theorem nearby (h : H22.Thick Q) (e : Q.deep X₀ t) (hu : 0 ≤ u) (hu' : 6*u ≤ t)
    (o : Fin 3) (hd : 0 < d) (a : ℕ) (hb : 0 < b) :
    Over Q (near Q o X₀ u hd a hb) o hd a hb (loc3 Q X₀) (12*u/Q.s) := by
  constructor
  · exact fun _ hp => (Finset.mem_filter.mp hp).2.inside e (by linarith) hu'
  · exact fun _ hp => (Finset.mem_filter.mp hp).2.close h hu

#print axioms nearby
end FH.S22
