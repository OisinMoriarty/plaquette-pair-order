/- One event for all admissible record data, including the core tests.
   It is dominated by the finite measurable sum used in the cut. -/
import FH.J9_Enum
import FH.J9_Meas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

variable {a ω N : ℝ} {v : V3_D} {V : Box} {k : ℕ} {hk : 5 ≤ k}

def validTimes (P : Params) (a ω : ℝ) (v : V3_D) (V : Box) (k : ℕ)
    (hk : 5 ≤ k) (d : CoreDatum) :=
  {ts : Fin d.n → ℝ | StrictMono ts ∧ X.CoreRec P a ω v V k hk (d.rcd ts)}

lemma valid_ms (P : Params) (a ω : ℝ) (v : V3_D) (V : Box) (k : ℕ)
    (hk : 5 ≤ k) (d : CoreDatum) : MeasurableSet (validTimes P a ω v V k hk d) := by
  unfold validTimes X.CoreRec
  refine MeasurableSet.inter (sm_meas d.n) (MeasurableSet.inter ?_
    (MeasurableSet.inter ((K.net_dm (constant _) (rm d)).2 0)
      (MeasurableSet.inter ((K.netp_dm (constant _) (rm d)).2 0)
        (good_ms measurable_id (rm d) P a ω v V _ k))))
  exact (Set.eq_univ_of_forall fun ts => X.rcd_half d ts).symm ▸ MeasurableSet.univ

def ticket (P : Params) (a ω : ℝ) (v : V3_D) (V : Box) (k : ℕ)
    (hk : 5 ≤ k) (lam : Record) (N : ℝ) (L : List Ev) (u w : Word) : ℝ≥0∞ :=
  FH.HX.Sh.ind (∃ d : CoreDatum, d.Ok (coreBox V k hk) ∧ (d.n:ℝ) ≤ N ∧
    Match (coreBox V k hk) lam d (validTimes P a ω v V k hk d) L u w)

lemma choose {f : List Ev → ℝ≥0∞}
    (r : Reads (coreBox V k hk) lam f (ticket P a ω v V k hk lam N)) :
    ∃ (F : Finset ℕ) (dat : ℕ → CoreDatum) (G : ∀ i, Set (Fin (dat i).n → ℝ)),
      Cells P a ω v V k hk F dat G ∧ (∀ i ∈ F, 4 * ((dat i).n:ℝ) ≤ 4*N) ∧
      Reads (coreBox V k hk) lam f (pick (coreBox V k hk) lam F dat G) := by
  obtain ⟨F,dt,inj,ok,all⟩ := enumerate (coreBox V k hk) N
  let G := fun i => validTimes P a ω v V k hk (dt i)
  have cell : Cells P a ω v V k hk F dt G :=
    ⟨⟨inj,fun i h => (ok i h).1,fun _ _ _ ht => ht.1,fun _ _ _ ht => ht.2.2.2.2.wf,
      fun i _ => valid_ms _ _ _ _ _ _ _ _⟩,fun _ _ _ ht => ht.2⟩
  refine ⟨F,dt,G,cell,fun i h => mul_le_mul_of_nonneg_left (ok i h).2 (by norm_num),?_⟩
  intro ℓ u w hu hw
  refine (r ℓ u w hu hw).trans ?_
  unfold ticket pick
  by_cases h : ∃ d : CoreDatum, d.Ok (coreBox V k hk) ∧ (d.n:ℝ) ≤ N ∧
      Match (coreBox V k hk) lam d (validTimes P a ω v V k hk d)
        (cross (coreBox V k hk) ℓ) u w
  · rw [ind_t h]
    obtain ⟨d,hd,hn,m⟩ := h
    obtain ⟨i,hi,e⟩ := all d hd hn
    exact (ind_t ⟨i,hi,by unfold G; rw [e]; exact m⟩).symm.le
  · rw [ind_f h]; exact zero_le _

end FH.J9
#print axioms FH.J9.choose
