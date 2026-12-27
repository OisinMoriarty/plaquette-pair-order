/-
For every open path the product of the local offers dominates the joint exponential moment. Different paths can use different subsets of probes.
-/
import FH.DT_FreeParent
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}


theorem inheritance {y : Word} {R : Box} {K : Finset ℕ} {π : List Timed}
    (h : ∀ j ∈ K, Squares.frozen R.sites (wordAt w π (u j)))
    (a : ∀ x ∈ R.sites, ∀ t, R.t0 < t → t < R.t1 →
      wordAt y (order (boundary lam R L) (innerList R ℓ)) t x = wordAt w π t x) :
    Flags R.sites (tests R u K) y (order (boundary lam R L) (innerList R ℓ)) := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨d,b,c⟩ := Finset.mem_filter.1 hj
  exact copy_frozen (h j d) (fun x hx => a x hx _ (by linarith) (by linarith))

theorem payment {K : ι → Finset ℕ} (h : 0 ≤ net τ) (a : F ℓ ≤ credit I B K) :
    er (Real.exp (net τ * F ℓ)) ≤ ∏ i ∈ I, er (Real.exp (bonus τ (B i) (K i))) := by
  have k := mul_le_mul_of_nonneg_left a h
  rw [credit,Finset.mul_sum] at k
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 k)).trans_eq ?_
  rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  rfl

set_option maxHeartbeats 500000 in
theorem path (p : Parent m Q) (d : Dv I B Q S) (h : FHGR.U.PotOkM P.ε₀ Φ)
    (wall : Unrestricted 16 Q lam) (n : blind m τ u l ⊆ S) (g : 0 ≤ net τ)
    (f : Counted I B lam u l F) (s : Srt ℓ)
    (r : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S)
    (hp : L.Perm (ℓ.filter fun y => Cr I B y.1 y.2)) (a : openRaw P Φ Q lam ℓ ≠ 0) :
    openRaw P Φ Q lam ℓ * er (Real.exp (net τ * F ℓ)) ≤
      er (Real.exp (pieceCost I B P.ε₀)) * er (L.map (ampL P 0 0)).prod *
      ∏ i ∈ I, localMix P Φ τ lam B u l L i (innerList (B i) ℓ) := by
  have ok : InB Q lam := fun x hx => ⟨(wall x hx).1,(wall x hx).2.1,(wall x hx).2.2.1⟩
  obtain ⟨v,w,hvw,c,b⟩ := piece_path d (P:=P) (g:=0) (b:=0) le_rfl h ok
    (e:=.open_) trivial s r hp a
  obtain ⟨K,bk,k⟩ := f ℓ
  have u' : L.Pairwise fun a b => a.1 ≠ b.1 :=
    hp.symm.pairwise ((s.sublist (List.filter_sublist ..)).imp fun t => t.ne) (fun t => t.symm)
  have y : ∀ x ∈ L, 0 < x.1 ∧ x.1 < m ∧ x.1 ∉ S := by
    rw [p.left,p.right] at r
    exact fun x hx => r _ (List.mem_filter.1 (hp.mem_iff.1 hx)).1
  refine (mul_le_mul' b (payment g bk)).trans ?_
  rw [mul_assoc,← Finset.prod_mul_distrib]
  refine mul_le_mul_left' (Finset.prod_le_prod' fun i hi => ?_) _
  rw [mul_comm]
  obtain ⟨m₀,p₀,j₀⟩ := k i hi
  have j : K i = ∅ ∨ good τ (B i) (boundary lam (B i) L) u (K i) :=
    p₀.imp_right (fun t => legal_probe d hi t n u' y m₀)
  exact enter (hvw i hi) m₀ j (inheritance j₀ (c i hi)) (s.sublist (List.filter_sublist ..))

end Free
end FH.DT
#print axioms FH.DT.Free.path

