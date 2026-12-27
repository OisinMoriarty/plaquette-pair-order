/-
  A single constrained cube. The allowed finite set of contact values
  comes from the laminate construction in K.lam. Only the selected
  nearby slopes need differentiability, and selection precedes refinement.
-/
import FH.SH_VStage
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


open FH.K
variable {q : V → ℝ} {c C M A B τ e : ℝ} {p : Cu} {N : ℕ}
def span (c C M : ℝ) := 8 * radius c C M * ((3:ℕ):ℝ)
def expense (B c C M : ℝ) := loss B M (M/c) (span c C M)

def Stage.ok (s : Stage p) (q : V → ℝ) (c C M A B τ : ℝ) (J Y : V → V) (v : V) (N : ℕ) : Prop :=
  ∀ d ∈ desc p N, Offer q (radius c C M) A B (fun x => J x + s.Z x)
    (fun x => budget q A B (M/c) τ (J x) v (Y x) + s.extra (expense B c C M) x) d

def Room (c C M e : ℝ) (p : Cu) (N : ℕ) :=
  ∀ (W : Set V), (∀ w ∈ W, ∀ i, |w i| ≤ radius c C M) →
    ∀ v ∈ K.Cm W 3, Sol W (span c C M) 1 N p (fun _ => v) e

theorem small (h : FHE.E1 q c C) (ha0 : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < τ)
    (J Y : V → V) {v : V} (hv : nE v ≤ M) (hs : Room c C M e p N) :
    ∃ s : Stage p, (∑ a ∈ s.E, K.cs 1 a.1) ≤ e ∧ s.ok q c C M A B τ J Y v N := by
  obtain ⟨b,hcap,hv'⟩ := contact h hv
  have hside : ∀ w ∈ Slim q b, ∀ i, |w i| ≤ radius c C M := fun w hw i =>
    (coord w i).trans (by linarith [cap_slim h hcap hw])
  obtain ⟨Z,P,E,H⟩ := hs (Slim q b) hside v hv'
  let s : Stage p := ⟨Z,b,E,H.meas,H.wz,⟨_,H.bd⟩,H.supp,fun a ha =>
    (H.sub a (Finset.mem_union_right _ ha)).2.2⟩
  refine ⟨s,H.cost,fun d hd => ?_⟩
  obtain ⟨⟨eqd,vd⟩,sub⟩ := mem_desc.1 hd
  obtain ⟨a,ha,hx⟩ := H.cov _ (sub (corner_mem d))
  have sub' := K.dy_sub ((H.sub a ha).1.trans eqd.ge) (corner_mem d) hx
  have hL : 0 ≤ expense B c C M := loss_nn hb _ _ _
  rcases Finset.mem_union.1 ha with ha | ha
  · obtain ⟨nb,z,hz,he⟩ := H.pure a ha
    obtain ⟨α,hα⟩ := exposed h ha0 hb ht hcap hz
    refine ⟨some α,fun _ => K.nb_desc nb vd ((H.sub a (Finset.mem_union_left _ ha)).1.trans eqd.ge) sub',
      fun x hxd => ?_⟩
    have h1 := hα (J x) v (Y x) (Z x) (he x (sub' hxd))
    exact h1.trans (add_le_add le_rfl (le_add_of_nonneg_right (mul_nonneg hL (hit_nn E x))))
  · refine ⟨none,fun h' => absurd rfl h',fun x hxd => ?_⟩
    have h1 := exceptional h ha0 hb ht hcap hv (H.bd x) (J x) (Y x)
    have h2 := le_mul_of_one_le_right hL (hit_ge ha (sub' hxd))
    exact h1.trans (add_le_add le_rfl (add_le_add le_rfl h2))

def idle (p : Cu) : Stage p :=
  ⟨fun _ => 0, 0, ∅,measurable_const,K.WZ.zero,⟨0,by simp⟩,fun _ _ => rfl,by simp⟩

theorem build_stage (h : FHE.E1 q c C) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < τ)
    (J Y : V → V) (hy : ∀ x, 4*nE (Y x) ≤ M) (v : V)
    (he : 0 ≤ e) (hs : Room c C M e p N) :
    ∃ s : Stage p, (∑ a ∈ s.E, K.cs 1 a.1) ≤ e ∧ s.ok q c C M A B τ J Y v N := by
  rcases le_total (nE v) M with hv|hv
  · exact small h ha hb ht J Y hv hs
  refine ⟨idle p,by simpa [idle] using he,fun d _ => ⟨none,fun h' => absurd rfl h',fun x _ => ?_⟩⟩
  simpa [idle,price,Stage.extra,hit,FHE.dot] using
    (reject_high (H:=M/c) h ha hb ht ((hy x).trans hv) (J x))

#print axioms small
#print axioms build_stage
end FH.QG.SH.VF
