/-
  A retained trial sees exactly the same crossed moves, end words on its sites, and proposal caps as before the cut.
-/
import FH.SH_MNest
import FH.U_B8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

variable {P : Params} {H : ℝ≥0∞} {rk : RankRule} {u v : ι → Word}

def trialRec (rk : RankRule) (Q : Box) (lam : Record) (G : Graph) (ℓ : List Ev)
    (T : Box) : Record :=
  ⟨wordAt lam.wlo (events lam Q G ℓ) T.t0,wordAt lam.wlo (events lam Q G ℓ) T.t1,
    hv T ℓ ++ capsOf rk T G⟩

theorem trialRec_eq (rk : RankRule) (Q : Box) {lam : Record} (hp : plain lam)
    (G : Graph) {n : ℕ} (s : Fin n → ℝ) (e : Fin n → FreeEvent) (T : Box) :
    trialRec rk Q lam G (lst s e) T =
      candRec rk ⟨Q,lam,G,⟨n,s,e⟩,false⟩ T := by
  have hf : events lam Q G (lst s e) = allActs (presG Q lam G) s e := by
    rw [no_caps hp]
    unfold events lst allActs
    rw [List.map_ofFn]
    rfl
  have he : halves T ⟨n,s,e⟩ = hv T (lst s e) := by
    unfold halves hv lst
    rw [List.ofFn_eq_map,List.flatMap_map];rfl
  unfold candRec trialRec MHist.word
  rw [hf]
  dsimp only
  rw [he]
  rfl

open Classical in
theorem Nest.keep {B T : Box} (h : Nest B T) {y : Ev} (hy : Kc T y.1 y.2) :
    inP B y.1 y.2 := by
  obtain ⟨ht,x,b,a₁,a₂,a₁',a₂',he,hm⟩ := hy.cross
  have hj : x ∈ B.sites ∧ nbr x b ∈ B.sites := by
    by_cases hx : x ∈ T.sites
    · exact ⟨(h.hold hx).1,(h.hold hx).2.1 b⟩
    have hn : nbr x b ∈ T.sites := by by_contra hf;exact hm (iff_of_false hx hf)
    exact ⟨(h.hold hn).2.2 _ b rfl,(h.hold hn).1⟩
  refine ⟨?_,h.t0.trans ht.1,ht.2.trans h.t1⟩
  rw [he]
  simpa [FreeEvent.units] using hj

theorem Nest.half {R T : Box} (h : Nest R T) (ℓ : List Ev) :
    hv T (part R ℓ) = hv T ℓ := by
  classical
  rw [← hv_filter,← hv_filter T ℓ]
  unfold part
  rw [List.filter_filter]
  congr 1
  exact List.filter_congr fun y _ => by
    rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact and_iff_left_of_imp fun hy => h.keep (y:=y) hy

theorem Paths.trial (p : Paths I B Q lam G L ℓ u v) (i : ι) (hi : i ∈ I)
    {T : Box} (ht : Nest (B i) T) (rk : RankRule) (P : Params) (H : ℝ≥0∞) :
    Admitted P H T (trialRec rk (B i) (recP (B i) lam L (u i) (v i)) G (part (B i) ℓ) T) ↔
      Admitted P H T (trialRec rk Q lam G ℓ T) := by
  have hp : T.t0 < T.t1 := by unfold Box.t1;linarith [T.hlen]
  unfold trialRec
  rw [ht.half]
  exact admit_iff P H
    (fun _ hx => p.word i hi _ (ht.hold hx).1 _ ht.t0 (hp.trans ht.t1))
    (fun _ hx => p.word i hi _ (ht.hold hx).1 _ (ht.t0.trans hp) ht.t1) _

#print axioms trialRec_eq
#print axioms Paths.trial
end FH.QG.SH.MF
