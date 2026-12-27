import FH.H22_Foot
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

variable {T : Tile} {f : Vec → ℝ} {i : Face}
open FH.Fin

def endtime (Q : Box) (i : Face) := if i = .thi then Q.t1 else Q.t0

theorem site_probe (g : Sloped f K) (h : Thick Q) (m : T ∈ tilesAt j)
    (t : T.f.temporal = true) (hx : x ∈ T.sites Q) :
    |wallProbe Q f x (endtime Q T.f) - Q.s*tmean_D f T| ≤ K*gap Q.s j := by
  have hr : Q.t0 ≤ Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
  refine g.probe h ha ?_ ?_ ?_ m
  · simp only [endtime];split <;> exact ⟨by first | exact hr | exact le_rfl,by first | exact hr | exact le_rfl⟩
  · cases e : T.f <;> simp [e,Face.temporal,endtime,faceDepth] at t ⊢
  · cases e : T.f <;> simp [e,Face.temporal,faceFoot] at t ⊢ <;> exact hb

def signedMass (P : Params) (a : Word) (x : Site) := ((a x).n:ℝ) - P.ν

def pieceSum (Q : Box) (i : Face) (z : Site → ℝ) (T : Tile) :=
  if T.f = i then siteSum Q z T else 0

theorem tile_cash_site (g : Sloped f K) (h : Thick Q) (m : T ∈ tilesAt j)
    (t : i.temporal = true) (P : Params) (a : Word) :
    |pieceSum Q i (fun x => signedMass P a x * wallProbe Q f x (endtime Q i)) T -
      pieceSum Q i (signedMass P a) T * (Q.s*tmean_D f T)| ≤
    (if T.f = i then ((T.sites Q).card:ℝ) else 0)*((2+|P.ν|)*(K*gap Q.s j)) := by
  by_cases e : T.f = i
  · subst i
    simp only [pieceSum,if_true,siteSum,Finset.sum_mul,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => (2+|P.ν|)*(K*gap Q.s j)) fun x hx => ?_).trans_eq (by simp))
    rw [←mul_sub,abs_mul]
    refine mul_le_mul ?_ (site_probe g h m t hx) (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    cases a x <;> norm_num [Letter.n]
  · simp [pieceSum,e]

#print axioms tile_cash_site
end FH.H22
