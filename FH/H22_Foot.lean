import FH.H22_SlopeWall
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

variable {a : Action} {T : Tile} {f : Vec → ℝ}

theorem depth_of_half (h : WellFormed Q lam) (ha : a ∈ lam.acts)
    (hk : a.kind = .half) : faceDepth Q a.f a.u.x a.t ≤ 8 := by
  obtain ⟨_,_,_,b,u⟩ := h a ha
  have y := (b hk).1
  have g := u (by simp [hk])
  cases e : a.f <;> rw [e] at g y <;> simp [Face.temporal] at y
  all_goals simp [faceDepth,g.2 hk]

theorem touched (h : Admitted c.P c.H Q lam) (k : CapsNear Q lam)
    (ha : a ∈ lam.acts) :
    a.foot = faceFoot a.f a.u.x a.t ∧ faceDepth Q a.f a.u.x a.t ≤ 8 := by
  have h1 : a.kind ≠ .added := by
    intro e
    have m : a ∈ lam.added := List.mem_filter.mpr ⟨ha,by simp [e]⟩
    rw [h.2.1] at m;contradiction
  have y := (h.1 a ha).2.2.2.2 h1
  constructor
  · revert y
    cases a.f <;> simp only [faceFoot] <;> first | exact fun t => t.1 | exact fun t => t
  · cases u : a.kind with
    | half => exact depth_of_half h.1 ha u
    | cap => exact k _ ha u
    | added => contradiction

theorem Sloped.probe (g : Sloped f K) (h : Thick Q) (hx : x ∈ Q.sites)
    (ht : t ∈ Set.Icc Q.t0 Q.t1) (hd : faceDepth Q T.f x t ≤ 8)
    (a : faceFoot T.f x t ∈ T.region Q) (m : T ∈ tilesAt j) :
    |wallProbe Q f x t - Q.s*tmean_D f T| ≤ K*gap Q.s j := by
  have hp := h.left.1
  rw [wallProbe,←mul_sub,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (g.near h hx ht hd a m) hp.le).trans_eq ?_
  field_simp

#print axioms touched
#print axioms Sloped.probe
end FH.H22
