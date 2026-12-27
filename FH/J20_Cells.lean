/- Cell counts and the support actually used by the open kernel. -/
import FH.J20_Rich
import FH.DT_Crowd
import FH.J16_Law
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J20
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17 FH.DT
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

open FH.J18 (Scope scale coef)
variable {H : ℝ}

variable {I : Finset CellT} {M : Multiset Ev}


def Valid (m : ℕ) (ℓ : List Ev) : Prop :=
  ∀ e ∈ ℓ, 0 < e.1 ∧ e.1 < m ∧ Mv m e.2

lemma valid_of {m : ℕ} (q : J12.Exact Q) (e : Q.L1 = m)
    (s : ts ∈ simplex Q n) (l : Legal Q ev) : Valid m (lst ts ev) := by
  have hm : 0 < m := by
    have t := Q.hlen
    rw [q.s3,←q.s1,e] at t
    exact_mod_cast t
  have t := J17.can q (by rw [←e];exact q.s1) hm
  rw [t] at s
  change ts ∈ simplex (FHG.tbox m m) n at s
  rw [box_sx hm] at s
  rw [t] at l
  change Legal (FHG.tbox m m) ev at l
  exact (lst_forall (p := fun y => 0 < y.1 ∧ y.1 < m ∧ Mv m y.2)).mpr fun i =>
    ⟨(s.2 i).1,(s.2 i).2,J18.legal_mv l i⟩

lemma valid_mono {f g : List Ev → ℝ≥0∞} (q : J12.Exact Q)
    (h : ∀ ℓ, Srt ℓ → Moves Q ℓ → Valid Q.L1 ℓ → f ℓ ≤ g ℓ) :
    hist S b Q lam f ≤ hist S b Q lam g := by
  unfold hist FHG.kernelF
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
    setLIntegral_mono' (Sx_meas Q.t0 Q.t1 n) fun ts ht => ?_
  by_cases u : weight S.P 0 b (PhiOn S.Φ Q .open_) Q lam.wlo lam.whi lam.timed ts ev = 0
  · simp [u]
  have l := J17.support u
  exact mul_le_mul_left' (h _ (srt_ofFn ev ht.1) (legal_iff.mp l) (valid_of q rfl ht l)) _

variable {e : Ev}
lemma Valid.cls_key (h : Valid m ℓ) (he : e ∈ ℓ) :
    key e ∈ cells m ∧ cls m (key e) e.1 e.2 := by
  obtain ⟨t,u,p⟩ := h _ he
  have w := p
  obtain ⟨x,o,a,b,a',b',f,hx,_⟩ := w
  have s : e.2.units.head?.map (·.x) = some x := by simp [f,FreeEvent.units]
  have c : src e = x := by simp [src,s]
  refine ⟨Finset.mem_product.mpr ⟨show src e ∈ _ by rw [c];exact hx,
    Finset.mem_range.mpr ((Nat.floor_lt t.le).mpr u)⟩,p,?_,(Nat.floor_eq_iff t.le).1 rfl⟩
  rw [s,key,c]

lemma count (m : ℕ) (z : CellT) (ℓ : List Ev) :
    wsum ℓ (fun e => tick (cls m z e.1 e.2)) = (nocc m z ℓ:ℝ) := by
  rw [wsum_count,nocc,Multiset.filter_coe]
  rfl

lemma sum_le (h : Valid m ℓ) (z : CellT) :
    wsum ℓ (fun e => tick (key e = z)) ≤ (nocc m z ℓ:ℝ) := by
  rw [← count]
  exact wsum_mono fun e he => tick_mono fun eq => eq ▸ (h.cls_key he).2

end FH.J20
#print axioms FH.J20.valid_mono
#print axioms FH.J20.sum_le
