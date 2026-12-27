/- A good parent history is tested directly against the actual
   endpoint words and half-actions. No discrete encoding is required. -/
import FH.J10_End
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


def Pass (P : Params) (a ω : ℝ) (v : V3_D) (V : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (ℓ : List Ev) : Prop :=
  let B := coreBox V k hk
  ((hv B ℓ).length:ℝ) ≤ allowance P V.s ∧ GoodCore P a ω v V B k (read B lam ℓ)

def Allowed (Q B : Box) (lam : Record) (ℓ : List Ev) : Prop :=
  Srt ℓ ∧ Moves Q ℓ ∧ (∀ y ∈ ℓ, y.1 ≠ B.t1) ∧ ∃ w, run (parent lam ℓ) lam.wlo = some w

def test (P : Params) (a ω : ℝ) (v : V3_D) (Q V : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (ℓ : List Ev) : ℝ≥0∞ :=
  FH.HX.Sh.ind (Allowed Q (coreBox V k hk) lam ℓ ∧ Pass P a ω v V k hk lam ℓ)

lemma read_eq (cl : Clean B lam) (h : Allowed Q B lam ℓ)
    (hu : u = first B lam ℓ) (hw : last B lam ℓ (cross B ℓ) u = some w) :
    recP B lam (cross B ℓ) u w = read B lam ℓ := by
  have ht := top_eq h.1 cl h.2.2.1 h.2.2.2 hu hw
  have nil : lam.acts.filter (fun a => inB B a) = [] := by
    simp only [List.filter_eq_nil_iff,decide_eq_true_eq]; exact cl.clear
  rw [recP,nil,List.nil_append,cross,hv_filter,hu,ht]; rfl

lemma crossing (cl : Clean B lam) (h : Allowed Q B lam ℓ)
    (hu : u = first B lam ℓ) (hw : last B lam ℓ (cross B ℓ) u = some w)
    (wf : WellFormed B (read B lam ℓ)) :
    ∃ d : CoreDatum, d.Ok B ∧ d.n = (hv B ℓ).length ∧ ∃ ts : Fin d.n → ℝ,
      StrictMono ts ∧ cross B ℓ = lst ts (events d) ∧ read B lam ℓ = d.rcd ts ∧
      netCount B (d.rcd ts) = 0 ∧ netParity B (d.rcd ts) = 0 := by
  have e := read_eq cl h hu hw
  rw [← e] at wf
  obtain ⟨off,nc,np⟩ := net h.2.1 hu hw (fun a ha => (wf a ha).1)
  have sub : Srt (cross B ℓ) := h.1.filter _
  obtain ⟨d,ok,_,ts,mono,lst',rec⟩ := records cl.clear sub
    (Q := Q) (fun y hy => ⟨of_decide_eq_true (List.mem_filter.1 hy).2,
      (h.2.1 y (List.mem_filter.1 hy).1).1⟩) off
  rw [rec] at nc np
  refine ⟨d,ok,?_,ts,mono,lst',e.symm.trans rec,nc,np⟩
  simpa [CoreDatum.rcd,read] using congrArg (fun r : Record => r.acts.length) (rec.symm.trans e)

lemma reads (cl : Clean (coreBox V k hk) lam) (P : Params) (a ω : ℝ) (v : V3_D) (Q : Box) :
    Reads (coreBox V k hk) lam (test P a ω v Q V k hk lam)
      (ticket P a ω v V k hk lam (allowance P V.s)) := by
  intro ℓ u w hu hw
  unfold test ticket
  by_cases h : Allowed Q (coreBox V k hk) lam ℓ ∧ Pass P a ω v V k hk lam ℓ
  swap
  · rw [ind_f h]; exact zero_le _
  obtain ⟨d,ok,cap,ts,mono,lst',rec,nc,np⟩ := crossing cl h.1 hu hw h.2.2.wf
  rw [ind_t h]
  refine (ind_t ⟨d,ok,?_,ts,⟨mono,X.rcd_half _ _,nc,np,?_⟩,lst',
    (read_eq cl h.1 hu hw).trans rec⟩).symm.le
  · rw [cap]; exact h.2.1
  · rw [← rec]; exact h.2.2

end FH.J10
#print axioms FH.J10.reads
