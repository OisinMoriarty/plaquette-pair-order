/- Measurability of the actual placement event. -/
import FH.J10_Event
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J10
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.J9
variable {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

open Classical
local notation "tm" => FH.HX.Cu.tmE

variable {V : Box} {k : ℕ} {hk : 5 ≤ k} {a ω : ℝ} {z v : V3_D}


open FH.K

lemma parent_eq (lam : Record) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    parent lam (lst ts ev) = allActs lam.timed ts ev := by
  rw [parent,lst,List.map_ofFn]; rfl

lemma hword (lam : Record) (ev : Fin n → FreeEvent) (t : ℝ) (B : Box) :
    Dm fun ts : Fin n → ℝ => rst B.sites (wordAt lam.wlo (parent lam (lst ts ev)) t) := by
  simp only [parent_eq,allActs_eq]
  exact (word_dm measurable_id (measurable_const (a := t)) lam.wlo
    (sort_dm measurable_id (symA lam.timed ev))).comp (rst B.sites)

lemma hv_eq (B : Box) (ev : Fin n → FreeEvent) (ts : Fin n → ℝ) :
    hv B (lst ts ev) = (symH B ts ev).map (evA ts) := by
  rw [← halves_eq]
  exact (halves_hv B ts ev).symm

lemma read_rm (lam : Record) (B : Box) (ev : Fin n → FreeEvent) :
    RM id (fun ts : Fin n → ℝ => read B lam (lst ts ev)) (fun ts => symH B ts ev) :=
  ⟨hword lam ev B.t0 B,hword lam ev B.t1 B,symH_dm (constant B) measurable_id ev,hv_eq B ev⟩

lemma pass_meas (P : Params) (a ω : ℝ) (v : V3_D) (V : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (ev : Fin n → FreeEvent) :
    MeasurableSet {ts : Fin n → ℝ | Pass P a ω v V k hk lam (lst ts ev)} := by
  let B := coreBox V k hk
  have h := read_rm lam B ev
  unfold Pass
  refine MeasurableSet.inter ?_ (good_ms measurable_id h P a ω v V B k)
  simp only [hv_eq,List.length_map]
  exact h.sy.pre {l | (l.length:ℝ) ≤ allowance P V.s}

lemma allowed_meas (Q B : Box) (lam : Record) (ev : Fin n → FreeEvent) :
    MeasurableSet {ts : Fin n → ℝ | Allowed Q B lam (lst ts ev)} := by
  have ord (ts : Fin n → ℝ) : Srt (lst ts ev) ↔ StrictMono ts := by
    rw [Srt,lst,List.pairwise_ofFn]; rfl
  have mv (ts : Fin n → ℝ) : Moves Q (lst ts ev) ↔
      ∀ i, (ev i).ok Q.sites ∧ (ev i).isPin = false :=
    lst_forall (p := fun y => y.2.ok Q.sites ∧ y.2.isPin = false)
  have ht (ts : Fin n → ℝ) : (∀ y ∈ lst ts ev, y.1 ≠ B.t1) ↔ ∀ i, ts i ≠ B.t1 :=
    lst_forall (p := fun y => y.1 ≠ B.t1)
  simp only [Allowed,ord,mv,ht,parent_eq,allActs_eq,K.run_map]
  refine MeasurableSet.inter (sm_meas n) (MeasurableSet.inter (MeasurableSet.const _)
    (MeasurableSet.inter ?_ ?_))
  · change MeasurableSet {ts : Fin n → ℝ | ∀ i, ts i ≠ B.t1}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (measurable_pi_apply i)
      (measurable_const (a := B.t1))).compl
  · exact (sort_dm measurable_id (symA lam.timed ev)).pre {l | ∃ w, runS l lam.wlo = some w}

theorem test_meas (P : Params) (a ω : ℝ) (v : V3_D) (Q V : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) : Meas (test P a ω v Q V k hk lam) := by
  intro n ev
  exact ind_meas ((allowed_meas Q (coreBox V k hk) lam ev).inter
    (pass_meas P a ω v V k hk lam ev))

end FH.J10
#print axioms FH.J10.test_meas
