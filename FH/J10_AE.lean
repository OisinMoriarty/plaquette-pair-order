/- The extra support restrictions in the measurable event are almost
   sure, with respect to the kernel at zero pin activity. -/
import FH.J10_Meas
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


lemma allowed_ae (B : Box) (hs : StrictMono ts) (hn : ∀ i, ts i ≠ B.t1) {Ψ : History → ℝ}
    (hw : weight P 0 b Ψ Q lam.wlo lam.whi lam.timed ts ev ≠ 0) :
    Allowed Q B lam (lst ts ev) := by
  obtain ⟨o,⟨w,hr,_⟩,p⟩ := FH.Fin.weight_ne hw
  refine ⟨srt_ofFn ev hs,?_,(lst_forall (p := fun y => y.1 ≠ B.t1)).2 hn,
    w,by rw [parent_eq]; exact hr⟩
  refine (lst_forall (p := fun y => y.2.ok Q.sites ∧ y.2.isPin = false)).2 fun i =>
    ⟨o i,?_⟩
  have i0 := p i
  change (ev i).isPin = false
  cases e : ev i with
  | move => rfl
  | pin => rw [e] at i0; simp [amplitude] at i0

def value (P : Params) (a ω : ℝ) (v : V3_D) (V : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (ℓ : List Ev) := FH.HX.Sh.ind (Pass P a ω v V k hk lam ℓ)

lemma mass_eq (S : State) (a ω : ℝ) (z v : V3_D) (Q V : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) :
    hist S (a • z) Q lam (value S.P a ω v V k hk lam) =
      hist S (a • z) Q lam (test S.P a ω v Q V k hk lam) := by
  let B := coreBox V k hk
  unfold hist FHG.kernelF
  refine tsum_congr fun n => tsum_congr fun ev => lintegral_congr_ae ?_
  refine (ae_restrict_iff' (Sx_meas Q.t0 Q.t1 n)).2
    ((ne_ae' (Set.countable_singleton B.t1)).mono fun ts hn hs => ?_)
  by_cases h : weight S.P 0 (a • z) (PhiOn S.Φ Q .open_) Q lam.wlo lam.whi lam.timed ts ev = 0
  · simp [h]
  have ok := allowed_ae B hs.1 (fun i => hn i) h
  unfold B at ok
  simp only [test,value,ind_and,ind_t ok,one_mul]

end FH.J10
#print axioms FH.J10.mass_eq
