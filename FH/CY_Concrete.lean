/-
The concrete corrected path model satisfies every local coupling and trial identity.
-/
import FH.CY_Stable
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {Q : Box}
  {hor : Bool} {g g' u χ t R : ℝ} {G : Finset (MkB d J)} {e : ExB d J}
  {ω : Hs d} {h : HB d J}

variable {Ω Ω' : Pl d → ℝ → Prop} {A : Finset (MkB d J)}
  {h' : HB d J} {X Y : Finset (RC d J)} {a : ℝ × Ac d}

open FH.R5

def model (d J : ℕ) [NeZero d] [NeZero J] (P : Params) (hor : Bool) : Domain (pmC d J P hor) where
  good := Regular
  balanced := BalB
  empty := by constructor <;> simp
  sub := Regular.mono

theorem core_deep {b : ℝ × ℝ × ℝ} {U : CbB d J}
    (q : TC (pmC d J P hor) b R U) (r : 2 ≤ R)
    (m : ∀ z ∈ A, z.cell ∈ (Bl b (R/20) : Finset (RC d J))) :
    ∀ z ∈ A, 0 < dep U.1 z.cell := by
  have t : R ≤ U.1.s := q.s1
  exact fun z hz => (show 0 < U.1.s/6 by linarith).trans_le (q.deep z.cell (m z hz)).2

theorem only_iff {M : PM} {X : Finset M.Cell} {G A : ML M}
    (e : Only (M:=M) X G A) (z : M.Mk) : z ∈ A ↔ z ∈ G ∧ M.mcell z ∈ X := by
  unfold Only at e;rw [←e];exact Finset.mem_filter

theorem only_pm (e : Only (M:=pmC d J P hor) X G A) : G.filter (fun z => z.cell ∈ X) = A := by
  ext z
  exact Finset.mem_filter.trans (only_iff e z).symm

theorem pmStable (z : Matched P g 0 t) (g0 : 0 ≤ g) (g1 : g ≤ 1)
    (r : 2 ≤ R) (r' : R ≤ t) : Stable (model d J P hor) g R := by
  refine ⟨z.trials (by linarith) (by linarith),?_,?_⟩
  · intro b U h G A q u e m v
    have k : Regular _ h A := Regular.restrict u (only_pm e)
    have p := Normal.net k U (trial_zone q r) (core_deep q r m) v G
    have s : U.1.s ≤ 2*R := q.s2
    exact ⟨p,z.adm U.2.2.1 (by linarith) p⟩
  intro b U h G A q u e m
  have k : Normal _ h ∅ := Regular.restrict u (only_pm (Only.empty e))
  exact (refill P U h (A:=G) (core_deep q r m) g0 g1).mono
    fun _ s => k.refill s (cb_len U)

#print axioms pmStable
end FH.CY
