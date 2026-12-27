/-
FH.S8_Congr. Open kernels read end words on the box alone,
by the pointwise proof of KG.zfree_congr, retaining g.
-/
import FH.KG_Shift
import FH.S8_Glue
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG
/-- **the kernel sees the prescribed actions site by site** -/
theorem zg_congr (g : ℝ) {S : State} (hP : PotOk S.P S.Φ) (Q : Box) {lam lam' : Record} (h1 : ∀ x ∈ Q.sites, lam.wlo x = lam'.wlo x) (h2 : ∀ x ∈ Q.sites, lam.whi x = lam'.whi x)
    (i1 : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) (i2 : ∀ a ∈ lam'.acts, a.u.x ∈ Q.sites) (ha : ∀ x ∈ Q.sites, ∀ t, alx x (fib t lam.timed) = alx x (fib t lam'.timed)) :
    Zg S g .open_ Q lam = Zg S g .open_ Q lam' := by
  unfold Zg Zcirc kernel
  refine tsum_congr fun n => tsum_congr fun ev => lintegral_congr fun ts => ?_
  change weight S.P g z3 _ Q _ _ _ ts ev = weight S.P g z3 _ Q _ _ _ ts ev
  rw [weight_wL, weight_wL]
  set ℓ : List Ev := List.ofFn fun i => (ts i, ev i)
  have j1 : ∀ {lam : Record}, (∀ a ∈ lam.acts, a.u.x ∈ Q.sites) → ∀ a ∈ lam.timed, ∀ u ∈ a.us, u.x ∈ Q.sites := fun h a ha u hu => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; rw [List.mem_singleton.1 hu]; exact h b hb
  have so := chron_so (lam.timed ++ ℓ.map HX.Cu.tmE)
  have so' := chron_so (lam'.timed ++ ℓ.map HX.Cu.tmE)
  have hA : ∀ x ∈ Q.sites, alx x (chron (lam.timed ++ ℓ.map HX.Cu.tmE)) = alx x (chron (lam'.timed ++ ℓ.map HX.Cu.tmE)) := fun x hx =>
    fibg_ext Prod.fst (alx_sorted so x) (alx_sorted so' x) fun t => by rw [alx_chron, alx_chron, fib_append, fib_append, alx_append, alx_append, ha x hx t]
  unfold wL; dsimp only
  by_cases ho : ∀ y ∈ ℓ, y.2.ok Q.sites
  swap; · rw [if_neg fun h => ho h.1, if_neg fun h => ho h.1]
  have u1 := units_in (j1 i1) ho
  have u2 := units_in (j1 i2) ho
  have e : (∃ v, run (chron (lam.timed ++ ℓ.map HX.Cu.tmE)) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x) ↔ ∃ v, run (chron (lam'.timed ++ ℓ.map HX.Cu.tmE)) lam'.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam'.whi x := by
    rw [run_on u1, run_on u2]
    exact forall_congr' fun x => forall_congr' fun hx => by rw [hA x hx, h1 x hx, h2 x hx]
  by_cases c : ∃ v, run (chron (lam.timed ++ ℓ.map HX.Cu.tmE)) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x
  swap; · rw [if_neg fun h => c h.2, if_neg fun h => c (e.2 h.2)]
  rw [if_pos ⟨ho, c⟩, if_pos ⟨ho, e.1 c⟩]
  obtain ⟨v2, hr2, -⟩ := e.1 c
  obtain ⟨v, hr, -⟩ := c
  have ew : occupation Q lam.wlo (chron (lam.timed ++ ℓ.map HX.Cu.tmE)) = occupation Q lam'.wlo (chron (lam'.timed ++ ℓ.map HX.Cu.tmE)) := by
    unfold occupation; congr 1; funext t; unfold count
    rw [Finset.sum_congr rfl fun x hx => by rw [word_on so so' hr hr2 hA h1 hx t]]
  have ep : PhiOn S.Φ Q .open_ ⟨lam.wlo, chron (lam.timed ++ ℓ.map HX.Cu.tmE)⟩ = PhiOn S.Φ Q .open_ ⟨lam'.wlo, chron (lam'.timed ++ ℓ.map HX.Cu.tmE)⟩ := by
    show PhiOpen _ _ _ = PhiOpen _ _ _
    unfold PhiOpen
    refine tsum_congr fun X => ?_
    by_cases hX : Q.inside X
    · rw [if_pos hX, if_pos hX]; exact hP.reads X _ _ (agree_on so so' hr hr2 hA h1 fun z hz => (hX z hz).1)
    · rw [if_neg hX, if_neg hX]
  rw [ew, ep]

#print axioms zg_congr
end FH.S8
