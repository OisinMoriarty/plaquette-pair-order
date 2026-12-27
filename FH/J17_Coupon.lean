/- A witness need only exist for each legal list. Its choice may
   depend arbitrarily on the whole history. -/
import FH.J17_Comp
import FH.J10_Net
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J17
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

def Legal (Q : Box) (ev : Fin n → FreeEvent) :=
  ∀ i, (ev i).ok Q.sites ∧ (ev i).isPin = false

lemma legal_iff : Legal Q ev ↔ Moves Q (lst ts ev) :=
  (lst_forall (p := fun y => y.2.ok Q.sites ∧ y.2.isPin = false)).symm

lemma support {Ψ : History → ℝ} {w u : Word} {pres : List Timed} (h : weight P 0 b Ψ Q w u pres ts ev ≠ 0) :
    Legal Q ev := by
  obtain ⟨o,-,p⟩ := FH.Fin.weight_ne h
  intro i
  refine ⟨o i,?_⟩
  have a := p i
  cases e : ev i with
  | move => rfl
  | pin => rw [e] at a; simp [amplitude] at a

lemma legal_in (h : Legal (FHG.tbox m m) ev) (hm : 0 < m) (q : ts ∈ Sx 0 m n) :
    ∀ i, Interior (FHG.tbox m m) (ts i) (ev i) := by
  intro i
  have t1 : (FHG.tbox m m).t1 = m := by simp [FHG.tbox,Box.t1,hm]
  refine ⟨(q.2 i).1,by rw [t1];exact (q.2 i).2,?_⟩
  have u := h i
  cases e : ev i with
  | pin => rw [e] at u; cases u.2
  | move x o a b a' b' => rw [e] at u; exact ⟨x,o,a,b,a',b',rfl,u.1⟩

def coupon (Q : Box) (W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞) :=
  FH.HX.Sh.up fun n ts ev => FH.HX.Sh.ind (Legal Q ev) * W n ts ev

lemma coupon_mm (Q : Box) (w : ∀ n ev, Measurable fun ts => W n ts ev) : MM (coupon Q W) :=
  up_meas _ fun n ev => measurable_const.mul (w n ev)

def Witness (Q : Box) (f : List Ev → ℝ≥0∞)
    (W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞) : Prop :=
  ∀ ℓ, Srt ℓ → Moves Q ℓ → ∃ n ts ev, StrictMono ts ∧
    (lst ts ev).Sublist ℓ ∧ f ℓ ≤ W n ts ev

lemma find (w : Witness Q f W) (s : Srt ℓ) (q : Moves Q ℓ) :
    ∃ L ≤ (ℓ : Multiset Ev), f ℓ ≤ coupon Q W L := by
  obtain ⟨n,t,e,h,p,c⟩ := w _ s q
  have u : Legal Q e := (legal_iff (ts := t)).mpr fun x hx => q x (p.subset hx)
  refine ⟨(lst t e : Multiset Ev),Multiset.coe_le.mpr p.subperm,?_⟩
  unfold coupon lst
  rw [← ms_list,up_eq _ _ h,ind_t u,one_mul]
  exact c

end FH.J17
#print axioms FH.J17.find
