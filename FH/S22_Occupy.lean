import FH.S22_Origin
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

set_option maxHeartbeats 750000 in
theorem Centered.prism (h : Centered X₀ p u) (s : 256 ≤ u)
    (hd : 0 < d) (hb : 0 < b) (t : (d:ℝ) ≤ u) (w : (a:ℝ) ≤ 2*u) (y : (b:ℝ) ≤ 2*u) :
    Within (prism o (rot o p) hd a hb) X₀ (6*u) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  rw [abs_le] at h₁ h₂ h₃
  intro i
  fin_cases o <;> fin_cases i <;>
    simp [R22.low,R22.high,x0,y0,x1,y1,Box.t1,phys,S22.prism,brick,
      register,rot_rot,shiftZ,Z] <;>
    constructor <;> linarith

theorem occupy (hw : R12.Fits W₀ (cand ph X₀ u v₀) tile)
    (s : 256 ≤ u) (hv : v₀ ∈ cubeS (1/8) u)
    (hd : 0 < d) (hb : 0 < W₀.tall) (t : (d:ℝ) ≤ u)
    (w : (W₀.along:ℝ) ≤ 2*u) (y : (W₀.tall:ℝ) ≤ 2*u)
    (hh : R12.Room Q (cand ph X₀ u v₀) D) (hu : 22 + 2*(d:ℝ) ≤ D) :
    W₀.index (cand ph X₀ u v₀) ∈ near Q W₀.dir X₀ u hd W₀.along hb :=
  Finset.mem_filter.mpr ⟨R12.belongs hw hh hu hd,
    (centered_origin hw s hv).prism (o:=W₀.dir) s hd hb t w y⟩

#print axioms occupy
end FH.S22
