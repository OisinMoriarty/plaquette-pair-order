/-
Every selected test has a sequence of regular presentations. This is an
approximation on the two unnormalized conditional kernels, with precisely
the two endpoint readings used by the record.
-/
import FH.Sync_Regular
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Sync
open Classical Lens General
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box}
  {a b : HB d J} {r s t H : ℝ} {x y : Pl d} {X : Finset ℝ}
  {c : ℝ → Pl d → ℝ}

omit [NeZero d] [NeZero J] in
theorem observe (H : ℝ) (r : ℝ) (ht : t ≠ r) (x : Pl d) :
    ∀ᶠ n in atTop, max r (perturb H n r x) < t ∨ t < min r (perturb H n r x) := by
  rcases ht.lt_or_gt with h|h
  · exact ((close H r x).eventually (lt_mem_nhds h)).mono
      fun _ p => .inr (lt_min h p)
  · exact ((close H r x).eventually (gt_mem_nhds h)).mono
      fun _ p => .inl (max_lt h p)

omit [NeZero J] in
theorem exhaustive (d : ℕ) (H : ℝ) (X : Finset ℝ) :
    (Tail (fun n => Safe X (perturb (d:=d) H n)))ᶜ.Countable := by
  apply (Finset.countable_toSet X).mono
  intro t ht
  by_contra h
  apply ht
  change ∀ᶠ n in atTop, ∀ r ∈ X, ∀ x : Pl d,
    max r (perturb H n r x) < t ∨ t < min r (perturb H n r x)
  rw [Filter.eventually_all_finset]
  intro r hr
  rw [Filter.eventually_all]
  exact observe H r (fun eq => h (eq.symm ▸ hr))

theorem reach (V : CbB d J) (w : Ret d J) (G₁ : Finset (MkB d J))
    (h : Clear J V.1 Set.univ) (q : Rim.Quiet (Rim.slices true J V.1) w.1) :
    Port.accessible V w G₁ Ready := by
  let X := anchors V.1 w.1
  let H := md J V.1.t1
  let u (n : ℕ) := perturb (d:=d) H n
  have hh : ∀ᶠ n in atTop, Plan J H X (u n) :=
    planned d (anchor_bound h) (md_pos _).2
  have step : ∀ n, ∃ v : Ret d J, Plan J H X (u n) →
      Port.Ends V.1 w.1 v.1 ∧ Compare Finset.univ (Safe X (u n)) w.1 v.1 ∧
      Ready V (extC V.1 v.1.1 G₁) := by
    intro n
    by_cases p : Plan J H X (u n)
    · let S := valid w.2 q p
      exact ⟨⟨play S,simple S⟩,fun _ => ⟨ends S (cb_len V) h,compare S,
        ⟨play S,G₁,rfl,regular S q⟩⟩⟩
    · exact ⟨w,fun h => (p h).elim⟩
  choose b hb using step
  refine ⟨_,b,exhaustive d H X,?_,?_,?_⟩
  · exact hh.mono fun n hn => (hb n hn).1
  · exact hh.mono fun n hn => (hb n hn).2.1
  · exact hh.mono fun n hn => (hb n hn).2.2

open FH.R6.CN (Data)
theorem reduce {s : Data} {k : ℕ} {hor : Bool} (hv : s.Valid) (hp : s.Period k d J)
    (hc : Tests.Scales s) (prev : ∀ i < k, General.Good s i)
    (f : Rim.subsetTest (Ready (d:=d) (J:=J)) s k hor) :
    Rim.sliced true s k d J hor :=
  Port.dense hv hp hc prev
    (fun V a G₁ _ _ _ _ ht q _ => reach V a G₁ (faces ht) q) f

theorem suffices_at {s : Data} {k : ℕ} {hor : Bool} (hv : s.Valid) (hp : s.Period k d J)
    (hc : Tests.Scales s) (prev : ∀ i < k, General.Good s i)
    (f : Rim.subsetTest (Ready (d:=d) (J:=J)) s k hor) :
    Part.C12On (s.M d J hor) good (Spn (s.initial d J hor)) s.g (s.R k)
      (s.S d J hor k).1 s.c.r₀ s.c.K s.c.Ccl s.c.ccl :=
  Rim.sufficient true hv hp hc prev (reduce hv hp hc prev f)

end FH.RiskH.Sync
#print axioms FH.RiskH.Sync.reach
#print axioms FH.RiskH.Sync.suffices_at
