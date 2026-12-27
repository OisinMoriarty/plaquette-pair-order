/-
Insert prescribed classes in an ordered labelled integral with variable event counts and arbitrary residual weights.
-/
import FH.RS16_Join
import FH.Q_Glue
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

open FH.HX.Sh (ind)
abbrev Config := Multiset (ℝ × FreeEvent)
def remainder (p : ℝ → FreeEvent → Prop) (G : Config → ℝ≥0∞)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (M : Config) :=
  FH.HX.Sh.ind (∀ x ∈ M, ¬p x.1 x.2) * G (ms ts ev + M)

theorem mm_rest (mG : MM G) {p : ℝ → FreeEvent → Prop} (hp : ∀ e, MeasurableSet {t | p t e}) :
    MM (remainder p G ts ev) :=
  (mG.addl ts ev).indmul (fun e => (hp e).compl)

theorem peel (mG : MM G) {p : ℝ → FreeEvent → Prop} (hp : ∀ e, MeasurableSet {t | p t e})
    {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (hB : B.Countable)
    (W : ∀ n, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞)
    (piece : ∀ n ts ev, ts ∈ Sx a' b' n → (∀ i, ts i ∉ B) →
        W n ts ev ≤ FH.HX.Sh.ind (∀ i, p (ts i) (ev i)) * J a b (remainder p G ts ev)) :
    (∑' n, ∑' ev, ∫⁻ ts in Sx a' b' n, W n ts ev) ≤ J a b G := by
  rw [shuffleT mG a b hp]
  refine ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (fun ev => ?_))
  have sub : Sx a' b' n ⊆ Sx a b n := fun ts h =>
    ⟨h.1,fun i => ⟨ha.trans_lt (h.2 i).1,(h.2 i).2.trans_le hb⟩⟩
  refine le_trans ?_ (lintegral_mono_set sub)
  exact lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ n)).2
    ((ne_ae' hB).mono (fun ts z y => piece n ts ev y z)))

theorem temporal (mG : MM G) (ha : a ≤ t) (hb : t ≤ b) :
    J a t (fun M => J t b (fun L => G (M+L))) ≤ J a b G := by
  refine peel mG (p := fun u _ => u < t) (fun _ => measurableSet_Iio)
    le_rfl hb Set.countable_empty (fun _ s e => J t b (fun L => G (ms s e + L))) ?_
  intro n ts ev h _
  rw [ind_t (fun i => (h.2 i).2),one_mul]
  exact QG.J_grow ha le_rfl (p := fun u _ => ¬u<t)
    (fun _ _ _ hm hn => False.elim (hn (fun i => not_lt_of_ge (hm.2 i).1.le)))

def lateral (Q : Box) (t : ℝ) (e : FreeEvent) : Prop :=
  (Q.t0 < t ∧ t < Q.t1) ∧ FHGR.CrossEv Q e
def interior (Q : Box) (t : ℝ) (e : FreeEvent) : Prop :=
  (Q.t0 < t ∧ t < Q.t1) ∧ e.ok Q.sites
theorem lat_meas (Q : Box) (e : FreeEvent) : MeasurableSet {t | lateral Q t e} :=
  measurableSet_Ioo.inter (MeasurableSet.const _)
theorem int_meas (Q : Box) (e : FreeEvent) : MeasurableSet {t | interior Q t e} :=
  measurableSet_Ioo.inter (MeasurableSet.const _)

theorem off_lat (he : e.ok Q.sites) : ¬ lateral Q t e := by
  rintro ⟨_,h⟩
  cases e with
  | pin => contradiction
  | move => exact h.2 (iff_of_true he.1 he.2.1)

theorem outer_clean (he : e.ok (outside Q d)) :
    ¬lateral Q t e ∧ ¬interior Q t e := by
  cases e with
  | pin => exact ⟨fun h => h.2.elim,fun h => (Finset.mem_sdiff.mp he.1).2 h.2.1⟩
  | move =>
    have i := (Finset.mem_sdiff.mp he.1).2
    have j := (Finset.mem_sdiff.mp he.2.1).2
    exact ⟨fun h => h.2.2 (iff_of_false i j),fun h => i h.2.1⟩

#print axioms temporal
end FH.RS16
