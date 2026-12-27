/-
  Off-lattice cut estimates. A common shuffle for arbitrary marked and tilted list functionals.
-/
import FH.KQ_Cut
import FH.U_FMeas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Sh FH.HX.Cu FH.R4
local notation "er" => ENNReal.ofReal

abbrev Pay := List Ev → ℝ≥0∞
def assign (W : Pay) (n : ℕ) (t : Fin n → ℝ) (e : Fin n → FreeEvent) := W (lst t e)
def Borel (W : Pay) := ∀ n (e : Fin n → FreeEvent),
  Measurable fun t : Fin n → ℝ => W (lst t e)
def mass (Q : Box) (W : Pay) := J Q.t0 Q.t1 (FH.HX.Sh.up (assign W))

theorem mass_eq (Q : Box) (W : Pay) : mass Q W =
    ∑' n, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n, W (lst ts ev) := by
  rw [mass,J_up]; rfl

theorem sorted {W : Pay} {L : List Ev} (h : Srt L) :
    FH.HX.Sh.up (assign W) (L : Multiset Ev) = W L := by
  obtain ⟨n,t,e,ht,rfl⟩ := srt_get L h
  rw [← ms_list, up_eq _ _ ht]
  rfl

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {W : Pay} {K : ℝ≥0∞} {κ : FreeEvent → ℝ≥0∞}
abbrev Pieces (ι : Type) := ι → List Ev → Word → Word → Pay
open Classical in
def Split (Q : Box) (I : Finset ι) (B : ι → Box) (S : Set ℝ)
    (W : Pay) (R : Pieces ι) (K : ℝ≥0∞) (κ : FreeEvent → ℝ≥0∞) : Prop :=
  ∀ {ℓ : List Ev}, Srt ℓ → (∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S) →
    W ℓ ≠ 0 → ∀ L, L.Perm (ℓ.filter fun y => Cr I B y.1 y.2) →
    ∃ u v : ι → Word,
      (∀ i ∈ I, ∀ x, x ∉ (B i).sites → u i x = .e ∧ v i x = .e) ∧
      W ℓ ≤ K * (L.map fun y => κ y.2).prod *
        ∏ i ∈ I, R i L (u i) (v i) (ℓ.filter fun y => inP (B i) y.1 y.2)

def summed (R : Pieces ι) (B : ι → Box) (L : List Ev) (i : ι) (M : Multiset Ev) :=
  ∑' c : Wd (B i).sites, FH.HX.Sh.up (assign (R i L c.1.1 c.1.2)) M

open Classical in
theorem Split.ms_le {R : Pieces ι} (h : Split Q I B S W R K κ) {k n : ℕ} {s : Fin k → ℝ}
    {e : Fin k → FreeEvent} {t : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (nd : ((ms s e + ms t ev).map Prod.fst).Nodup)
    (ht : ∀ y ∈ ms s e + ms t ev, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S)
    (c1 : ∀ i, Cr I B (s i) (e i))
    (c2 : ∀ x ∈ ms t ev, ¬ Cr I B x.1 x.2) :
    FH.HX.Sh.up (assign W) (ms s e + ms t ev) ≤ K * (∏ i, κ (e i)) *
      ∏ i ∈ I, summed R B (lst s e) i ((ms t ev).filter fun y => inP (B i) y.1 y.2) := by
  obtain ⟨N,u,f,hu,eq⟩ := srt_ex nd
  let ℓ := lst u f
  have hℓ : (ℓ : Multiset Ev) = ms s e + ms t ev := (ms_list u f).symm.trans eq
  have so : Srt ℓ := srt_ofFn f hu
  have hc := (ms_forall (p := Cr I B)).2 c1
  rw [← hℓ,sorted so]
  by_cases hw : W ℓ = 0
  · rw [hw]; exact zero_le _
  have hl : (lst s e).Perm (ℓ.filter fun y => Cr I B y.1 y.2) := by
    rw [← Multiset.coe_eq_coe,← ms_list,← Multiset.filter_coe,hℓ,Multiset.filter_add,
      Multiset.filter_eq_self.2 hc,Multiset.filter_eq_nil.2 c2,add_zero]
  obtain ⟨u',v',hs,hh⟩ := h so (fun y hy => ht y (by rw [← hℓ];exact hy)) hw _ hl
  have e1 : ((lst s e).map fun y => κ y.2).prod = ∏ i, κ (e i) := by
    rw [lst,List.map_ofFn, List.prod_ofFn]; rfl
  rw [e1] at hh
  refine hh.trans (mul_le_mul' le_rfl (Finset.prod_le_prod' fun i hi => ?_))
  have hp : ((ℓ.filter fun y => inP (B i) y.1 y.2 : List Ev) : Multiset Ev) =
      (ms t ev).filter fun y => inP (B i) y.1 y.2 := by
    rw [← Multiset.filter_coe,hℓ,Multiset.filter_add,
      Multiset.filter_eq_nil.2 fun x hx h => hc x hx i hi h,zero_add]
  rw [← hp]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (⟨(u' i,v' i),hs i hi⟩ : Wd (B i).sites))
  exact (sorted (so.filter _)).symm

#print axioms mass_eq
#print axioms Split.ms_le
end FH.QG.SH.MF
