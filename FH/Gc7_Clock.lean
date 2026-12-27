/-
FH.Gc7_Clock. The small field is uniformly negligible below the volume-dependent cutoff.
-/
import FH.Gc7_Cut
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
variable {e : FHG.Flag} {U : FHG.MPot}
variable {x T J W L N I V Y b' K D : ℝ}

theorem ck (F : FHG.Fix3) (h : (1/FHG.cstar F.X.P₀)^(1/F.ξ) ≤ CK) : 0 < CK :=
  (Real.rpow_pos_of_pos (one_div_pos.mpr (cs F)) _).trans_le h

theorem within (hf : F.Ok) (h : (1/FHG.cstar F.X.P₀)^(1/F.ξ) ≤ CK)
    (hd : 1 ≤ (d:ℝ)) (hu : 0 < u) (hg : FHGR.G11 F d g)
    (l : FHG.cstar F.X.P₀ * u^F.ξ ≤ Real.log (1/g)) :
    Real.log (1/g) ≤ (d:ℝ)^(F.κs/F.ξ) ∧ u ≤ CK*(d:ℝ)^(F.κs/F.ξ) := by
  obtain ⟨k0, x0, _⟩ := FHGR.exps9 hf
  have t : 0 < F.X.P₀.θ₁ := lt_trans (by have := hf.x.g11.1; positivity) hf.x.g11.2.2.2.2.1
  have x1 : F.ξ ≤ 1 := by unfold FHG.Fix3.ξ; linarith [hf.x.g4]
  let L := Real.log (1/g)
  have l0 : 0 < L := (mul_pos (cs F) (Real.rpow_pos_of_pos hu _)).trans_le l
  have w0 : 0 < FHG.wd F d := Real.exp_pos _
  have lg : L ≤ (d:ℝ)^F.κs := by
    unfold L
    rw [one_div,Real.log_inv]
    have v := Real.log_le_log w0 hg.1
    unfold FHG.wd at v
    rw [Real.log_exp] at v
    linarith
  have s := cs F
  have a : u^F.ξ ≤ 1 / FHG.cstar F.X.P₀ * L := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ s]; linarith
  have v := Real.rpow_le_rpow (by positivity) a (show 0 ≤ 1/F.ξ by positivity)
  rw [← Real.rpow_mul hu.le,mul_one_div_cancel x0.ne',Real.rpow_one,Real.mul_rpow (by positivity) l0.le] at v
  refine ⟨lg.trans (Real.rpow_le_rpow_of_exponent_le hd
    ((le_div_iff₀ x0).mpr (mul_le_of_le_one_right k0.le x1))), v.trans ?_⟩
  refine mul_le_mul h ?_ (by positivity) (ck F h).le
  apply (Real.rpow_le_rpow l0.le lg (show 0 ≤ 1/F.ξ by positivity)).trans_eq
  rw [← Real.rpow_mul (Nat.cast_nonneg d)]
  ring_nf

theorem tiny (hf : F.Ok) (h : (1/FHG.cstar F.X.P₀)^(1/F.ξ) ≤ CK)
    (c : 0 < Cy) (k : 0 < K) :
    ∀ᶠ d : ℕ in atTop, ∀ g y u, FHGR.G11 F d g → FHG.Fld.nm y ≤ Cy * (d:ℝ)^(-F.γ) →
    1 ≤ u → FHG.cstar F.X.P₀ * u^F.ξ ≤ Real.log (1/g) →
    y.nm * ((10*K + 64) * (Real.log (1/g) * u^3)) ≤ 1 := by
  have gap : -F.γ + (F.κs/F.ξ)*4 < 0 := by
    have a := hf.g2
    rw [mul_div_assoc] at a
    linarith
  let z := F.κs/F.ξ
  have a := ck F h
  have t := (tendsto_rpow_neg_atTop (show 0 < -(-F.γ + z*4) by unfold z; linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have c0 : 0 < Cy * (10*K+64) * CK^3 := by positivity
  filter_upwards [t.eventually (gt_mem_nhds (one_div_pos.mpr c0)),eventually_ge_atTop 1] with d v w
  intro g y u hg hy hu hl
  have u0 : 0 < u := by linarith
  have p := cs F
  have l0 := (mul_pos p (Real.rpow_pos_of_pos u0 _)).trans_le hl
  obtain ⟨b,r⟩ := within hf h (by exact_mod_cast w) u0 hg hl
  have d0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  change (d:ℝ)^(-(-(-F.γ + z*4))) < _ at v
  rw [neg_neg,lt_div_iff₀ c0,Real.rpow_add d0,Real.rpow_mul d0.le] at v
  norm_num at v
  calc
    _ ≤ Cy * (d:ℝ)^(-F.γ) * ((10*K+64)*((d:ℝ)^z * (CK*(d:ℝ)^z)^3)) := by
      apply mul_le_mul hy _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul b (pow_le_pow_left₀ u0.le r 3)
        (by positivity) (by positivity)) (by positivity)
    _ ≤ 1 := by linarith only [v]

#print axioms within
#print axioms tiny
end FH.Gc7
