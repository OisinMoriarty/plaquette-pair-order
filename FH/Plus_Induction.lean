/-
The full C13 bound follows at every stage from the price at this stage in Part G
and the C12 and C13 fields strictly below it. No C13 instance is used at level k.
-/
import FH.Plus_Data
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R6.CN
open FH.C FH.HI FH.PA FH.PB Classical
open FHG (Fix3 Par)
open FH.RiskH.Bridge (C13At c13_of_costs)
open FH.CN (C12At spn_lokS)

namespace Data
variable {s : Data} {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool} {k : ℕ}


theorem Valid.volume (hv : s.Valid) (Q : Box) (h : FHG.Rj s.F s.q k ≤ Q.s) :
    128 ≤ Q.s :=
  hv.hs.trans ((Rj_ge0 hv.hc hv.h1 k).trans ((hv.he k).le.trans h))

theorem Valid.ordinary (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    {Q : Box} (hcube : Q.IsCube) (h : FHG.Rj s.F s.q k ≤ Q.s) (ω : History) :
    FHG.PhiOnM ((FH.P.modelP s.D (FH.R6.prefB s.D s.b s.cst)).pref
      s.F s.q s.μ k FHG.Fld.zero s.g) Q .open_ [] ω ≤ Q.s ^ 3 / 2 := by
  rw [FH.P.modelP_pref hv.hsub]
  exact open_small (Φ:=s.Φ) hv.hc hv.h1 hv.ho (fun _ _ => FH.R6.prefB_zero ..)
    (fun _ => FH.R6.prefB_empty ..) (hv.inc prev) hcube (hv.volume Q h) ω

theorem Valid.torus (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (hp : s.Period k d J) (hor : Bool) (V : CbB d J) (h : FHG.Rj s.F s.q k ≤ V.1.s)
    (ω : HB d J) :
    -(V.1.s ^ 3 / 2) ≤ ((s.S d J hor k).1.on (cls' V.1) 0 ω ∅).re := by
  have pr := hv.prior hp hor prev
  have md := (hv.base k d J hor hp).1
  have hs := hv.volume V.1 h
  obtain ⟨a,ha⟩ := cls_in_ball (d:=d) (J:=J) V.2.1 hs
  have hc : ((cls' (d:=d) (J:=J) V.1).card : ℝ) ≤ s.c.Cv * V.1.s ^ 3 :=
    (Nat.cast_le.mpr (Finset.card_le_card ha)).trans (md.geo.ball_card a _ (by linarith))
  exact torus_lower (c:=thin s.c (s.A+1)) (thin_ok hv.hc hv.hA)
    hv.h1 pr.c17 pr.pot (cls' V.1) (s:=V.1.s) (by linarith) hc hv.ht ω

/-- The lower estimate for one level, using genuinely earlier levels only. -/
theorem Valid.lower (hv : s.Valid) (prev : ∀ j < k, s.Good j) (lc : s.LC k)
    (hp : s.Period k d J) (hor : Bool) :
    C13At s.g (s.R k) (s.A + 1) (s.S d J hor k).1 := by
  exact c13_of_costs lc hv.hg d J hor (hv.he k)
    (fun V h _ => hv.ordinary prev V.2.1 h)
    (fun V h _ => hv.torus prev hp hor V h)

/-- The full original bridge conclusion at each level from C12 alone. -/
theorem Valid.all (hv : s.Valid) (lc : ∀ j ≤ k, s.LC j) (c12 : ∀ j ≤ k, s.C12 j) :
    s.Good k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have prev : ∀ j < k, s.Good j := fun j hj =>
      ih j hj (fun i hi => lc i (by omega)) (fun i hi => c12 i (by omega))
    intro d J _ _ hor hp
    exact ⟨c12 k le_rfl d J hor hp,hv.lower prev (lc k le_rfl) hp hor⟩

end Data
end FH.R6.CN
#print axioms FH.R6.CN.Data.Valid.lower
#print axioms FH.R6.CN.Data.Valid.all

