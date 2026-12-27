/- A single split of the trace. Test 6 remains unchanged. -/
import FH.J23_Budget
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

open FH.HX.Sh (ind_t ind_f ind_le ind_meas)
variable {G : ℕ → V3_D → ℝ} {Y : V3_D → ℝ} {L : ℕ}

structure Six (P : Params) (a : ℝ) (Qv : Box) (k : ℕ) (r : Record) : Prop where
  t6a : ∀ p ∈ coreTiles P Qv k, Bad P P.h₀ p.1 r p.2 → p.2.width p.1 < Qv.s ^ P.ζ
  t6b : open Classical in ∑ p ∈ (coreTiles P Qv k).filter (fun p => Bad P P.h₀ p.1 r p.2), p.2.width p.1 ^ 3 ≤
    Qv.s ^ (-10 * P.σ) * (a ^ 2 * Qv.s ^ 3)

def fail6 (P : Params) (a : ℝ) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (cp : ℕ) (o : Site) (i : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  let V := plot Q k cp o i t
  let r := J10.read (coreBox V k hk) lam ℓ
  FH.HX.Sh.ind (¬ Six P a V k r)

lemma partition (P : Params) (a : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (cp : ℕ) (lam : Record) (o : Site) (L : ℕ) (u : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :
    let V := plot Q k cp o u t
    let r := readAt Q k hk cp lam o u t ℓ
    let N := levels P Q.s k
    er (∑ p ∈ coreTiles P V k, item P a v r p) ≤
      bill P a v Q k hk cp lam o (Finset.range L) u t ℓ +
      bill P a v Q k hk cp lam o (Finset.Ico L N) u t ℓ := by
  intro V r N
  have h : Finset.range N ⊆ Finset.range L ∪ Finset.Ico L N := by
    intro j; simp;omega
  have z : Disjoint (Finset.range L) (Finset.Ico L N) :=
    Finset.disjoint_left.mpr fun j a b => (Finset.mem_range.mp a).not_ge (Finset.mem_Ico.mp b).1
  refine (sum_er P V k (item P a v r)).trans ?_
  unfold bill
  rw [← Finset.sum_union z]
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => zero_le _)

lemma pt (P : Params) (a ω : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (cp : ℕ) (lam : Record) (o : Site) (L : ℕ) (u : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev)
    (d : 0 < Q.s) (hw : 0 < ω) :
    let N := levels P Q.s k
    J21.miss P a ω v Q k hk lam cp o u t ℓ ≤
      over P a ω v Q k hk cp lam o (Finset.range L) u t ℓ +
      over P a ω v Q k hk cp lam o (Finset.Ico L N) u t ℓ +
      fail6 P a Q k hk lam cp o u t ℓ := by
  intro N
  let g := fun I => bill P a v Q k hk cp lam o I u t ℓ
  let m := allowance ω a Q.s
  have h : 0 ≤ m := by unfold m allowance;positivity
  unfold over
  by_cases e : er m < g (Finset.range L)
  · rw [ind_t e];exact (ind_le _).trans (le_self_add.trans le_self_add)
  by_cases f : er m < g (Finset.Ico L N)
  · rw [ind_t f];exact (ind_le _).trans (le_add_self.trans le_self_add)
  have q := (partition P a v Q k hk cp lam o L u t ℓ).trans
    (add_le_add (le_of_not_gt e) (le_of_not_gt f))
  rw [← ENNReal.ofReal_add h h, ENNReal.ofReal_le_ofReal_iff (add_nonneg h h),
    show m+m = ω*(a^2*Q.s^3) by unfold m allowance;ring] at q
  by_cases b : Six P a (plot Q k cp o u t) k (readAt Q k hk cp lam o u t ℓ)
  · unfold J21.miss
    rw [ind_f (not_not.mpr ⟨b.t6a,b.t6b,q⟩)]
    exact zero_le _
  · unfold fail6
    unfold readAt at b
    dsimp only
    rw [ind_t b]
    exact (ind_le _).trans le_add_self

end FH.J23
#print axioms FH.J23.pt
