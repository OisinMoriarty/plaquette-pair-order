/- Summing the OpenTrace estimate on the fine levels. -/
import FH.J23_Prices
import FH.J23_Cover
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}

variable {q : Slot} {U : ℝ}


def per (P : Params) (a : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (cp : ℕ) (lam : Record) (o : Site) (j : ℕ)
    (u : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  ∑ q ∈ slots k j, value P a v Q k hk cp lam o q u t ℓ

def bill (P : Params) (a : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (cp : ℕ) (lam : Record) (o : Site) (I : Finset ℕ)
    (u : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  ∑ j ∈ I, per P a v Q k hk cp lam o j u t ℓ

lemma per_meas (P : Params) (a : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (cp : ℕ) (lam : Record) (o : Site) (j : ℕ)
    (u : Draw Q.s k cp) (t : ℝ) : Meas (per P a v Q k hk cp lam o j u t) :=
  fun n ev => Finset.measurable_sum _ fun q _ => value_meas P a v Q k hk cp lam o q u t n ev

lemma bill_meas (P : Params) (a : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (cp : ℕ) (lam : Record) (o : Site) (I : Finset ℕ)
    (u : Draw Q.s k cp) (t : ℝ) : Meas (bill P a v Q k hk cp lam o I u t) :=
  fun n ev => Finset.measurable_sum _ fun j _ => per_meas P a v Q k hk cp lam o j u t n ev

lemma per_cost (s : Frame P₀ c S Q a b lam C k cp U) (o : Site) (v : V3_D)
    (l : j < levels S.P Q.s k) :
    J12.Cost S b Q lam (per S.P a v Q k s.hk cp lam o j)
      (er ((slots k j).card * tariff S.P.σ a (factor U v) (radius Q.s k j))) := by
  obtain ⟨Φ,p⟩ := s.rep
  have w := add_cost p (I := slots k j) (fun _ h => value_cost s l h o v)
    (fun q _ i t _ => value_meas _ _ _ _ _ _ _ _ _ _ i t)
  unfold per
  simpa only [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast] using w

def tail (k L N : ℕ) (F d a σ : ℝ) := amp k F * (a^2*d^3 / 2^L * 2 + N * d^(2+σ))

lemma fine_cost (s : Frame P₀ c S Q a b lam C k cp U) (o : Site) (v : V3_D) (L : ℕ) :
    let N := levels S.P Q.s k
    J12.Cost S b Q lam (bill S.P a v Q k s.hk cp lam o (Finset.Ico L N))
      (er (tail k L N (factor U v) Q.s a S.P.σ)) := by
  intro N
  obtain ⟨Φ,p⟩ := s.rep
  have f : 0 ≤ factor U v := by have := s.up;unfold factor;positivity
  have d := s.room.1
  refine (add_cost p (I:=Finset.Ico L N)
    (fun j h => per_cost s o v (j:=j) (Finset.mem_Ico.mp h).2)
    (fun _ _ i t _ => per_meas _ _ _ _ _ _ _ _ _ _ i t)).mono (fun _ _ _ => le_rfl) ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (rates k L N d s.ok.exp.σpos.le f a))
  exact le_of_eq (ENNReal.ofReal_sum_of_nonneg (fun _ _ => by unfold tariff radius;positivity)).symm

end FH.J23
#print axioms FH.J23.fine_cost
