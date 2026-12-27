/- The fixed lattice experiment is sufficient for J10.Averaged. -/
import FH.J12_Cheap
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J12
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b z v : V3_D} {n k cp : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ : ℝ}

variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {Ok : State → ℝ → Prop}
    {R : Run A P₀ c} {cper Cq : ℝ} {j : ℕ}


lemma room (R : Run A P₀ c) (k j : ℕ) (cp' : (cp:ℝ) = c.cP) :
    ∀ᶠ n in atTop, Room (dj (R.D n) j) k cp := by
  let L := max (1024*k:ℝ) (max (128*k:ℝ) (2*cp:ℝ) * 2^(k+1))
  have hcp : 1 ≤ cp := by
    have hh : (1:ℝ) ≤ (cp:ℝ) := by rw [cp'];exact le_trans (by norm_num [b₀]) (R.ok 0).d1.cPb
    exact_mod_cast hh
  filter_upwards [J8.side_est R j 0 0 one_pos,
    R.top.eventually ((side_top j).eventually (eventually_gt_atTop L))] with n m h
  change L < side (R.D n) j at h
  obtain ⟨a,b⟩ := max_lt_iff.1 h
  have e := max_le_iff.1 ((le_div_iff₀ (by positivity : 0 < (2:ℝ)^(k+1))).2 b.le)
  rw [dj,(exact_origin m.1).2.1]
  exact ⟨lt_of_le_of_lt (by positivity) a,hcp,a.le,e⟩

def cheap (S : State) (Q : Box) (lam : Record) (a ω : ℝ) (z v : V3_D)
    (k : ℕ) (hk : 5 ≤ k) (cp : ℕ) (o : Site) : Prop :=
  Cost S (a • z) Q lam (fun i : Draw Q.s k cp => fun t =>
    miss S.P a ω v (plot Q k cp o i t) k hk lam) (er (1/2))

lemma select (hq : Exact Q) (h : Room Q.s k cp) (hs : FH.KQ.Sup S Φ)
    (hz : Zfree S (a • z) .open_ Q lam ≠ 0)
    (ht : Zfree S (a • z) .open_ Q lam ≠ ⊤)
    (low : cheap S Q lam a ω z v k hk cp o) :
    ∃ V : ℝ → Box,
    (∀ θ ∈ phases, Eligible Q Q.s cp o k hk θ (V θ)) ∧
    er (1/2) ≤ ∫⁻ θ in phases, prob S Q lam a ω z v (V θ) k hk := by
  letI := h.draw
  obtain ⟨i,p,m,bd,cst⟩ := Cost.pick low
  exact ⟨plot Q k cp o i,fun θ t => eligible hq h hk o i t,
    premium m (fun θ t => account hs hz ht (bd θ t)) cst⟩

end FH.J12
#print axioms FH.J12.select
