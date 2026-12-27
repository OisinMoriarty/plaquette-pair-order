/-
FH.N8_Standard. StdAt fixes the bare pressure level sufficiently to
apply F.4 to every sequence admitted in Part F. The comparison follows
by using the actual model at zero slope and arbitrarily small ε₀.
-/
import FH.U_T3
import FH.HX_SF
import FH.F4_Bare
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.N8
open FH FH.HX FH.HX.Pm FH.T FH.T.U
open FHG (Model Fix3 Par InI prm Thr)
variable [FHGR.U.Item3] {M : Model} {F : Fix3} {Cs ps cp : ℝ}

def PureBound (τ ps : ℝ) :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → -(2 * τ * FHG.minE (Hr (FH.F4.oS a b))) ≤ ps * (a * b)

theorem pure_of_std (hM : M.Ok) (hs : SubE M) (hf : FHGR.U.Adm3 F)
    (ht : F.X.P₀.τ = M.τ) (st : StdAt M Cs ps)
    (tie : ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ m, FHG.Sub M q.ε 0 m →
        FH.F4.PTie (prm M F q 0 m) cp) : PureBound F.X.P₀.τ ps := by
  intro a b ha hb
  let A := -(2 * F.X.P₀.τ * FHG.minE (Hr (FH.F4.oS a b)))
  let B := (a : ℝ) * b
  change A ≤ ps * B
  by_contra! h
  have gap : 0 < A - ps * B := by linarith
  have b0 : 0 < B := by unfold B; exact_mod_cast Nat.mul_pos ha hb
  obtain ⟨e, he, hs⟩ := hs
  obtain ⟨t, st⟩ := st F hf ht
  obtain ⟨t', ht'⟩ := tie
  obtain ⟨q, hq⟩ := Par.exists_ok (F := F) ((t.sup t').sup
    ⟨2 * (Cs + cp) * B / (A - ps * B), fun _ _ _ _ => 0, e, he⟩)
  obtain ⟨m,hm⟩ := hs q.ε 0 hq.e.1 hq.right.e.2.2.2 (by simp)
  have cm := hM.pos.2.2.2.2
  have e0 := hq.e0.1
  have hi : InI M F q 1 0 := by unfold InI; rw [abs_zero]; positivity
  have sp := (abs_le.mp (st q hq.left.left 1 0 m le_rfl hi hm).2.2).2
  have htie : A ≤ ((prm M F q 0 m).p + cp*q.ε₀) * B := ht' q hq.left.right m hm a b ha hb
  have df : 2 * (Cs + cp) * B / (A - ps * B) ≤ q.Df := hq.right.Df.1
  have z := mul_le_mul_of_nonneg_right ((div_le_iff₀ gap).mp df) e0.le
  have w := mul_le_mul_of_nonneg_right hq.e0.2.2 gap.le
  linarith only [z,w,htie,mul_le_mul_of_nonneg_right sp b0.le,gap]

omit [FHGR.U.Item3] in
theorem pok_of_std {rk : RankRule} {X : Fixd} {c : Case}
    (pure : PureBound X.P₀.τ X.pst) (pri : FH.U.SPrior rk X c) :
    FH.F4.POk c.P X.P₀.τ X.Cst X.Cst := by
  refine ⟨pri.same.1, pri.par.2.2.2.1, pri.std.1, pri.std.2.1, ?_⟩
  intro a b ha hb
  rw [pri.same.1]
  exact (pure a b ha hb).trans (mul_le_mul_of_nonneg_right
    (by linarith [(abs_le.mp pri.std.2.2).1]) (by positivity))

#print axioms pure_of_std
#print axioms pok_of_std
end FH.N8
