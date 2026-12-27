/-
The inherited names have the exact initial price. Anchoring preserves the
graph weight and the torus histories, including arbitrary edge windings.
-/
import FH.P84R_Stage
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (ZT Fld)
attribute [local irreducible] FHG.cps
variable {q : World} {G : FHG.Graph} {Fl : List FHG.Flag}
    {L J : ℕ} {r₀ rm : ℝ}
namespace Stage

theorem anchored (g : FHGR.U.GraphOkT L J G)
    (k : FHG.FlagsOkT r₀ rm L J Fl) (r : 256 ≤ r₀)
    (P : Params) (Φ : FHG.MPot) :
    ZT P 0 Fld.zero Φ L J (FHG.anchorG G) (flags P ⊤ P84T.actual (P84T.atlas g) Fl) =
      ZT P 0 Fld.zero Φ L J G (fun h => (Fl.map fun F => F.probR P ⊤ (h.rec' P84T.actual)).prod) := by
  unfold ZT
  rw [FHG.Anchor.same_edge]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun w _ => tsum_congr fun n =>
    tsum_congr fun ev => lintegral_congr fun ts => ?_)
  have h := P84T.atlas_list (h:=⟨L,J,FHG.perW w,G,⟨n,ts,ev⟩⟩) (P:=P) (H:=⊤) g k r
  exact congrArg (_ * ·) h

theorem start (r : q.rk = rank) (lo : 1024 ≤ q.r₀) (hi : 8*q.rm ≤ q.L)
    (per : q.L ≤ q.J) (g : FHGR.U.GraphOkT q.L q.J G)
    (v : q.live (folded (P84T.initial (FHG.Anchor.ok g))))
    (k : FHG.FlagsOkT q.r₀ q.rm q.L q.J Fl) :
    ∃ a : Stage q, a.f = 0 ∧ a.amount = q.raw G Fl := by
  obtain ⟨N,t⟩ := P84T.start_names g k lo hi per
  let a : Stage q := ⟨_,P84T.initial (FHG.Anchor.ok g),N,Fl,[],v,k,Retained.empty ..⟩
  refine ⟨a,rfl,?_⟩
  rw [a.expressed]
  change expW (q.price G.E Fl) * ZT q.P 0 Fld.zero q.Φ q.L q.J (FHG.anchorG G)
    (P84T.probes (P84T.initial (FHG.Anchor.ok g)) N q.P ⊤ (Fl++[])) = _
  rw [List.append_nil,funext (t q.P ⊤),anchored g k (by linarith)]
  unfold World.raw
  rw [r]
  rfl

#print axioms anchored
#print axioms start
end Stage
end FH.P84R
