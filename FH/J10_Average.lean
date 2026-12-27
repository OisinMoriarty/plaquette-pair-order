/- D.17' reduced to the averaged parent-law tests of items 1 and 2. -/
import FH.J10_Phases
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J10
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.J9
variable {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

open Classical
local notation "tm" => FH.HX.Cu.tmE

variable {V : Box} {k : ℕ} {hk : 5 ≤ k} {a ω : ℝ} {z v : V3_D}

variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {Ok : State → ℝ → Prop} {cper Cq : ℝ}

def prob (S : State) (Q : Box) (lam : Record) (a ω : ℝ) (z v : V3_D)
    (V : Box) (k : ℕ) (hk : 5 ≤ k) :=
  hist S (a • z) Q lam (value S.P a ω v V k hk lam) / Zfree S (a • z) .open_ Q lam

lemma prob_one (S : State) (Q : Box) (lam : Record) (a ω : ℝ) (z v : V3_D)
    (V : Box) (k : ℕ) (hk : 5 ≤ k) : prob S Q lam a ω z v V k hk ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul,← hist_one]
  exact ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
    lintegral_mono fun ts => mul_le_mul_left' (ind_le _) _

def Eligible (Q : Box) (d : ℝ) (cp : ℕ) (o : Site) (k : ℕ) (hk : 5 ≤ k)
    (θ : ℝ) (V : Box) : Prop :=
  V.IsNearCube 0 ∧ V.s = d ∧ (cp : ℤ) ∣ V.x1 - o.1 ∧ (cp : ℤ) ∣ V.x2 - o.2 ∧
  (∃ i : ℤ, V.t0 = θ + i) ∧ FHGR.InB Q (coreBox V k hk) (floorSize V.s k)

def Averaged (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) : Prop :=
  ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) →
    ∀ (g : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R g q →
  ∀ cp : ℕ, (cp : ℝ) = c.cP → b₀ ∣ cp →
  ∀ z v, HasGrad q z v → ∀ (k : ℕ) (hk : 5 ≤ k), ∀ ω > 0,
  ∃ j₁, ∀ j ≥ j₁, ∀ᶠ n in atTop,
  let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
  ∀ lam, Best S c.str Q (a • z) lam →
  ∀ o : Site, ∃ V : ℝ → Box,
    (∀ θ ∈ phases, Eligible Q (dj D j) cp o k hk θ (V θ)) ∧
    er (1/2) ≤ ∫⁻ θ in phases, prob S Q lam a ω z v (V θ) k hk

lemma distance (R : Run A P₀ c) (j k : ℕ) :
    ∀ᶠ n in atTop, 16 < floorSize (dj (R.D n) j) k := by
  filter_upwards [side_est R j 0 0 one_pos,
    R.top.eventually ((R8.Q.side_top j).eventually (eventually_gt_atTop (16*2^(k+1))))] with n h d
  rw [floorSize,dj,(R8.Q.exact_origin h.1).2.1,lt_div_iff₀ (by positivity)]
  exact d

theorem place (h16 : c.str ≤ 16) (h : Averaged A P₀ c Ok) : Place A P₀ c Ok := by
  intro R ok g q lim cp cp' dv z v hg k hk ω hw
  obtain ⟨j₀,H⟩ := h R ok g q lim cp cp' dv z v hg k hk ω hw
  refine ⟨1/4,by norm_num,j₀,fun j hj => ?_⟩
  filter_upwards [H j hj,distance R j k] with n avg far
  intro S D Q a lam hl o
  obtain ⟨V,eligible,mean⟩ := avg lam hl o
  obtain ⟨Θ,m,s,l,big⟩ := extract (fun _ => prob_one _ _ _ _ _ _ _ _ _ _) mean
  refine ⟨Θ,m,s,l,fun θ hθ => ?_⟩
  obtain ⟨cube,e,x,y,t,geom⟩ := eligible θ (s hθ)
  refine ⟨V θ,cube,e,x,y,t,geom,_,test_meas _ _ _ _ Q _ _ _ _,
    reads (clean (hl.wall16 h16) geom (by rw [e]; exact far)) _ _ _ _ _,?_⟩
  rw [← mass_eq]
  exact ratio_mul (big θ hθ)

theorem d17_of_average [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (pos : 0 ≤ c.cμ)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (sup : ∀ R : Run A P₀ c, (∀ n, Ok (R.S n) (R.D n)) →
      ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (hc : 0 < cper) (j16 : K.J16 A P₀ c Ok cper Cq)
    (p : Averaged A P₀ c Ok) : X.D_17'c A P₀ c Ok :=
  d17_of_place h0 h16 pos p4 sup hc j16 (place h16 p)

end FH.J10
#print axioms FH.J10.d17_of_average
