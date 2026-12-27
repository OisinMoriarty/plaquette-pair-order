/- Separate the two solved clock tests from the remaining cost.
   The surface and gap inequalities below are those in GoodCore. -/
import FH.J16_Three
import FH.J16_Rates
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J16
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)
open FH.J14 (Sample)
variable {ι : Type} {x : ℝ≥0∞}


lemma mono {f g : List Ev → ℝ≥0∞} (h : ∀ ℓ, Srt ℓ → Moves Q ℓ → f ℓ ≤ g ℓ) :
    hist S b Q lam f ≤ hist S b Q lam g := by
  unfold hist FHG.kernelF
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
    setLIntegral_mono' (FH.HX.Sh.Sx_meas Q.t0 Q.t1 n) fun ts ht => ?_
  by_cases z : weight S.P 0 b (PhiOn S.Φ Q .open_) Q lam.wlo lam.whi lam.timed ts ev = 0
  · simp [z]
  obtain ⟨o,-,p⟩ := FH.Fin.weight_ne z
  refine mul_le_mul_left' (h _ (srt_ofFn ev ht.1) ?_) _
  refine (lst_forall (p := fun y => y.2.ok Q.sites ∧ y.2.isPin = false)).2 fun i =>
    ⟨o i,?_⟩
  have i0 := p i
  change (ev i).isPin = false
  cases e : ev i with
  | move => rfl
  | pin => rw [e] at i0; simp [amplitude] at i0

def Gap (P : Params) (a d : ℝ) (r : Record) : Prop :=
  ((gaps r.clock).map fun g => logp (qAp P d / g)).sum ≤ d ^ P.σ * (a ^ 2 * d ^ 3) / d

structure Surface (P : Params) (a ω : ℝ) (v : V3_D) (Qv : Box) (k : ℕ) (r : Record) : Prop where
  t6a : ∀ p ∈ coreTiles P Qv k, Bad P P.h₀ p.1 r p.2 → p.2.width p.1 < Qv.s ^ P.ζ
  t6b : open Classical in ∑ p ∈ (coreTiles P Qv k).filter (fun p => Bad P P.h₀ p.1 r p.2), p.2.width p.1 ^ 3 ≤
    Qv.s ^ (-10 * P.σ) * (a ^ 2 * Qv.s ^ 3)
  t7 : open Classical in ∑ p ∈ (coreTiles P Qv k).filter (fun p => p.2.width p.1 ≤ 3 * Qv.s ^ P.ζ),
    p.2.width p.1 * max 0 (KP p.1 r p.2 - P.C₀ * Qv.s ^ (2 * P.σ) * p.2.width p.1 ^ 2) ≤
      Qv.s ^ (-10 * P.σ) * (a ^ 2 * Qv.s ^ 3)
  trace : ∑ p ∈ coreTiles P Qv k, p.2.width p.1 ^ 3 *
    hfun (flux P p.1 r p.2 / p.2.width p.1 ^ 2 - a * p.2.f.dot v) ≤ ω * (a ^ 2 * Qv.s ^ 3)

def unpaid (P : Params) (a ω : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (cp : ℕ) (o : Site) (i : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  let V := plot Q k cp o i t
  let r := J10.read (coreBox V k hk) lam ℓ
  FH.HX.Sh.ind (¬ (Gap P a Q.s r ∧ Surface P a ω v V k r))

lemma fail_cost (hp : 0 < Q.s) (hk : 5 ≤ k)
    (i : Draw Q.s k cp) (lat : (plot Q k cp o i θ).OnLattice)
    (s : Srt ℓ) (h : Moves Q ℓ) :
    miss P a ω v (plot Q k cp o i θ) k hk lam ℓ ≤
      J15.inc P Q k cp o i θ ℓ +
        (bad P Q k cp o i θ ℓ + unpaid P a ω v Q k hk lam cp o i θ ℓ) := by
  have u := FH.HX.Sh.ind_le (¬ Pass P a ω v (plot Q k cp o i θ) k hk lam ℓ)
  rcases lt_or_ge (J15.inc P Q k cp o i θ ℓ) 1 with l|l
  swap
  · exact (u.trans l).trans le_self_add
  rcases lt_or_ge (bad P Q k cp o i θ ℓ) 1 with r|r
  swap
  · exact ((u.trans r).trans le_self_add).trans le_add_self
  let V := plot Q k cp o i θ
  let B := coreBox V k hk
  let x := J10.read B lam ℓ
  by_cases f : Gap P a Q.s x ∧ Surface P a ω v V k x
  swap
  · have z : unpaid P a ω v Q k hk lam cp o i θ ℓ = 1 := ind_t f
    rw [z]
    exact (u.trans le_add_self).trans le_add_self
  obtain ⟨cnt,two⟩ := J15.low hp hk lat l lam
  have ok : Pass P a ω v V k hk lam ℓ :=
    ⟨cnt,J15.wf h B lam,two,avoid h s r B lam,f.1,f.2.t6a,f.2.t6b,f.2.t7,f.2.trace⟩
  have e : miss P a ω v V k hk lam ℓ = 0 := ind_f (not_not.2 ok)
  exact e.le.trans (zero_le _)

end FH.J16
#print axioms FH.J16.fail_cost
