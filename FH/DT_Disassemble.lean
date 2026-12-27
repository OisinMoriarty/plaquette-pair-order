/-
A division estimate with arbitrary measurable local kernels. The incoming test may depend on the full history. The only pointwise requirement is factorization on valid simplexes.
-/
import FH.DT_CurrentD9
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

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

abbrev Raw := ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞
abbrev Loc (ι : Type) := List Ev → ι → Multiset Ev → ℝ≥0∞

def Split (Q : Box) (S : Set ℝ) (I : Finset ι) (B : ι → Box)
    (W : Raw) (K : ℝ≥0∞) (κ : FreeEvent → ℝ≥0∞) (G : Loc ι) : Prop :=
  ∀ n ts ev, ts ∈ Sx Q.t0 Q.t1 n → (∀ i, ts i ∉ S) →
  ∀ L : List Ev, L.Perm ((lst ts ev).filter fun y => Cr I B y.1 y.2) →
    W n ts ev ≤ K * (L.map fun y => κ y.2).prod *
      ∏ i ∈ I, G L i (((lst ts ev).filter fun y => inP (B i) y.1 y.2 : List Ev) : Multiset Ev)

variable {W : Raw} {K : ℝ≥0∞} {κ : FreeEvent → ℝ≥0∞} {G : Loc ι} {U : ι → ℝ≥0∞}

theorem split_apply (u : Split Q S I B W K κ G) {s : Fin k → ℝ} {e : Fin k → FreeEvent}
    {t : Fin n → ℝ} {v : Fin n → FreeEvent}
    (hs : s ∈ Sx Q.t0 Q.t1 k) (ht : t ∈ Sx Q.t0 Q.t1 n) (cs : ∀ i, Cr I B (s i) (e i))
    (ct : ∀ x ∈ ms t v, ¬ Cr I B x.1 x.2) (h1 : ∀ i, s i ∉ S)
    (h2 : ∀ i, t i ∉ S ∪ Set.range s) :
    FH.HX.Sh.up W (ms s e + ms t v) ≤ K * (∏ i, κ (e i)) *
      ∏ i ∈ I, G (lst s e) i ((ms t v).filter fun y => inP (B i) y.1 y.2) := by
  have nd : (((ms s e + ms t v).map Prod.fst)).Nodup := by
    rw [Multiset.map_add]
    refine Multiset.nodup_add.2 ⟨ms_nodup.2 hs.1.injective, ms_nodup.2 ht.1.injective, ?_⟩
    refine Multiset.disjoint_left.2 fun {x} hx hy => ?_
    simp only [ms,Multiset.map_map,Multiset.mem_map,Function.comp_apply] at hx hy
    obtain ⟨i,_,rfl⟩ := hx
    obtain ⟨j,_,hj⟩ := hy
    exact h2 j (Or.inr ⟨i,hj.symm⟩)
  obtain ⟨N,r,ev,h,eM⟩ := srt_ex nd
  have hs' : ∀ x ∈ ms s e, Cr I B x.1 x.2 := ms_forall.2 cs
  have rng : ∀ x ∈ ms r ev, Q.t0 < x.1 ∧ x.1 < Q.t1 ∧ x.1 ∉ S := by
    rw [eM]
    intro x hx
    rcases Multiset.mem_add.1 hx with a | a
    · exact (ms_forall (p:=fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2
        (fun i => ⟨(hs.2 i).1,(hs.2 i).2,h1 i⟩) x a
    · exact (ms_forall (p:=fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2
        (fun i => ⟨(ht.2 i).1,(ht.2 i).2,fun u => h2 i (Or.inl u)⟩) x a
  have b := (ms_forall (p:=fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).1 rng
  have perm : (lst s e).Perm ((lst r ev).filter fun y => Cr I B y.1 y.2) := by
    rw [← Multiset.coe_eq_coe,← Multiset.filter_coe,← ms_list,← ms_list,eM,
      Multiset.filter_add,Multiset.filter_eq_self.2 hs',Multiset.filter_eq_nil.2 ct,add_zero]
  rw [← eM,up_eq _ _ h]
  refine (u N r ev ⟨h,fun i => ⟨(b i).1,(b i).2.1⟩⟩ (fun i => (b i).2.2) _ perm).trans_eq ?_
  have a : ((lst s e).map fun y => κ y.2).prod = ∏ i, κ (e i) := by
    rw [lst,List.map_ofFn,List.prod_ofFn]
    rfl
  rw [a]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← Multiset.filter_coe,← ms_list,eM,Multiset.filter_add,
    Multiset.filter_eq_nil.2 (fun x hx h => hs' x hx i hi h),zero_add]

theorem inside (D : Dv I B Q S) {G : ι → Multiset Ev → ℝ≥0∞}
    (me : ∀ i, MM (G i)) (b : ∀ i ∈ I, J (B i).t0 (B i).t1 (G i) ≤ U i) (K : ℝ≥0∞) :
    J Q.t0 Q.t1 (fun M => K * (FH.HX.Sh.ind (∀ x ∈ M, ∃ i ∈ I, inP (B i) x.1 x.2) *
      ∏ i ∈ I, G i (M.filter fun x => inP (B i) x.1 x.2))) ≤ K * ∏ i ∈ I, U i := by
  have e : ∀ ev, MeasurableSet {t : ℝ | ∃ i ∈ I, inP (B i) t ev} := fun ev => by
    rw [show {t : ℝ | ∃ i ∈ I, inP (B i) t ev} = ⋃ i ∈ I, {t | inP (B i) t ev} by ext; simp]
    exact Finset.measurableSet_biUnion _ fun i _ => inP_meas (B i) ev
  rw [J_mul (MM.indmul (G := fun M => ∏ i ∈ I, G i (M.filter fun x => inP (B i) x.1 x.2))
    (fun n ev => Finset.measurable_prod _ fun i _ => ((me i).filt (inP_meas (B i))) n ev)
    (p := fun t ev => ∃ i ∈ I, inP (B i) t ev) e),
    J_classes Q.t0 Q.t1 (fun i => inP_meas (B i)) me I fun i hi j hj t ev h h' => D.inj hi hj h h']
  refine mul_le_mul_left' (Finset.prod_le_prod' fun i hi => ?_) _
  exact (J_window (D.sub i hi).2.1 (D.sub i hi).2.2 (p := inP (B i)) (fun _ _ h => h.2) (G i)).trans
    (b i hi)

theorem integrate (D : Dv I B Q S) (u : Split Q S I B W K κ G)
    (mW : ∀ n ev, Measurable fun ts => W n ts ev)
    (mG : ∀ L i, MM (G L i))
    (localBound : ∀ L i, i ∈ I → J (B i).t0 (B i).t1 (G L i) ≤ U i)
    {A : ℝ} (hA : 0 ≤ A) (hκ : ∑' ev, κ ev ≤ er A) :
    J Q.t0 Q.t1 (FH.HX.Sh.up W) ≤ K * (∏ i ∈ I, U i) * er (Real.exp (A*(Q.t1-Q.t0))) := by
  rw [shuffleT (up_meas W mW) Q.t0 Q.t1 (Cr_meas I B)]
  have len : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  refine le_trans ?_ (FH.HX.Cu.exp_sum κ len hA hκ (K * ∏ i ∈ I, U i))
  refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun e => lintegral_mono_ae
    ((ae_restrict_iff' (Sx_meas _ _ k)).2 ((ne_ae' D.cnt.countable).mono fun s h1 hs => ?_))
  by_cases c1 : ∀ i, Cr I B (s i) (e i)
  swap; · rw [ind_f c1, zero_mul]; exact zero_le _
  rw [ind_t c1,one_mul,mul_right_comm K]
  refine le_trans ?_ (inside D (mG (lst s e)) (localBound _) _)
  refine J_le (D.cnt.union (Set.finite_range s)).countable fun n t v ht h2 => ?_
  by_cases c2 : ∀ x ∈ ms t v, ¬ Cr I B x.1 x.2
  swap; · rw [ind_f c2, zero_mul]; exact zero_le _
  have b : ∀ x ∈ ms t v, ∃ i ∈ I, inP (B i) x.1 x.2 := fun x hx => by
    have e := c2 x hx
    unfold Cr at e
    push_neg at e
    exact e
  rw [ind_t c2,one_mul,ind_t b,one_mul]
  exact split_apply u hs ht c1 c2 h1 h2
end Partition
end FH.DT
#print axioms FH.DT.Partition.integrate

