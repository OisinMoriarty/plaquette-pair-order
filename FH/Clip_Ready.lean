/-
The reduction to regular presentations inside the restricted class.
The approximating records have the same free events, so they contain no
free pin when the rate is zero.
-/
import FH.Clip_NP_Port_Dense
import FH.Clip_NP_Rim_Close
import FH.Sync_Access
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Pure
open Classical FH.RiskH.NP.Lens FH.RiskH.NP.General
open FH.RiskH.Sync (Setup play played simple ends compare regular planned anchors anchor_bound
  perturb Plan Safe exhaustive valid)
open FH.RiskH.Lens (Clear Compare)
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {g : ℝ} {a : HB d J} {X : Finset ℝ} {H : ℝ}
  {c : ℝ → Pl d → ℝ}

/-- As Sync.Ready, and without a free pin when g = 0. -/
def Ready (g : ℝ) (V : CbB d J) (e : ExB d J) : Prop :=
  ∃ (w : HB d J) (G₁ : Finset (MkB d J)),
    extC V.1 w.1 G₁ = e ∧ FH.RiskH.Sync.Regular V.1 w ∧ Fine g w.1

theorem fine_play (S : Setup a X H c) (h : Fine g a.1) : Fine g (play S).1 := by
  refine ⟨simple S,fun h0 t e he => ?_⟩
  rcases (played S _).mp he with ⟨u,hu,eq⟩|⟨r,_,x,_,eq⟩
  · cases Sum.inl.inj eq
    exact h.2 h0 _ _ hu
  · unfold FH.RiskH.Sync.prescribe at eq
    cases eq

theorem reach {s : Data} (V : CbB d J) (w : Ret s.g d J) (G₁ : Finset (MkB d J))
    (h : Clear J V.1 Set.univ)
    (q : FH.RiskH.Rim.Quiet (FH.RiskH.Rim.slices true J V.1) w.1) :
    NP.Port.accessible (s:=s) V w G₁ (Ready s.g) := by
  let X := anchors V.1 w.1
  let H := md J V.1.t1
  let u (n : ℕ) := perturb (d:=d) H n
  have hh : ∀ᶠ n in atTop, Plan J H X (u n) :=
    planned d (anchor_bound h) (md_pos _).2
  have step : ∀ n, ∃ v : Ret s.g d J, Plan J H X (u n) →
      FH.RiskH.Port.Ends V.1 w.1 v.1 ∧ Compare Finset.univ (Safe X (u n)) w.1 v.1 ∧
      Ready s.g V (extC V.1 v.1.1 G₁) := by
    intro n
    by_cases p : Plan J H X (u n)
    · let S := valid w.2.1 q p
      exact ⟨⟨play S,fine_play S w.2⟩,fun _ => ⟨ends S (cb_len V) h,compare S,
        ⟨play S,G₁,rfl,regular S q,fine_play S w.2⟩⟩⟩
    · exact ⟨w,fun h => (p h).elim⟩
  choose b hb using step
  refine ⟨_,b,exhaustive d H X,?_,?_,?_⟩
  · exact hh.mono fun n hn => (hb n hn).1
  · exact hh.mono fun n hn => (hb n hn).2.1
  · exact hh.mono fun n hn => (hb n hn).2.2

theorem reduce {s : Data} {k : ℕ} {hor : Bool} (hv : s.Valid) (hp : s.Period k d J)
    (hc : FH.RiskH.Tests.Scales s) (prev : ∀ i < k, General.Good s i)
    (f : NP.Rim.subsetTest (Ready (d:=d) (J:=J) s.g) s k hor) :
    NP.Rim.sliced true s k d J hor :=
  NP.Port.dense hv hp hc prev
    (fun V a G₁ _ _ _ _ ht q _ => reach V a G₁ (faces ht) q) f

end FH.RiskH.NP.Pure
#print axioms FH.RiskH.NP.Pure.reduce
