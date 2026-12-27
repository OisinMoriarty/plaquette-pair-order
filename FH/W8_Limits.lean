/-
FH.W8_Limits. S-prior implies the size bounds for the frame,
and bounded tile discrepancies imply zero limiting flux.
-/
import FH.W8_Admit
import FH.Y_F1
open Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.W8
open FH
variable {X : Fixd} {P : Params} {rk : RankRule} {c : ℕ → Case}

lemma surface (hX : FixOk X) :
    ∀ᶠ s : ℝ in atTop, ∀ P, SameP X.P₀ P → 192 * s^(2+P.σ) ≤ TT P ⊤ s := by
  have hp : 2+X.P₀.σ < 3 - 2*X.P₀.γ := by linarith [hX.g11.1,hX.g11.2.1]
  filter_upwards [small_pow hp 192 one_pos,eventually_gt_atTop 0] with s x hs P hp
  have h1 : 0 < P.p₁ := hp.2.2.2.2.2.1.symm ▸ hX.g12.1
  rw [TT,amp_top P h1 s hs,hp.2.1,hp.2.2.1]
  refine x.trans_eq ?_
  rw [one_mul, ← Real.rpow_mul_natCast hs.le, ← Real.rpow_natCast (x := s) 3, ← Real.rpow_add hs]
  push_cast; ring_nf

lemma density (h : FH.U.Sqv rk X (4 * X.Cst) c) (n : ℕ) :
    |(c n).P.ν - 1| ≤ 1/2 := by
  have p := h.pri n
  have e := p.old.par.2.2.2
  have k := (mul_le_mul_of_nonneg_left p.df e.1).trans e.2.2
  nlinarith [p.old.std.2.1]

theorem flux_lim (hX : FixOk X) (h : FH.U.Sqv rk X (4 * X.Cst) c) {R : ℕ → Box}
    (lat : ∀ᶠ n in atTop, (R n).OnLattice) :
    FluxLim (fun n => { c n with H := ⊤, Hact := ⊤ }) R (fun n => ends (c n).P (R n)) (fun _ => 0) := by
  intro f j k l hk hl
  rw [Metric.tendsto_nhds]
  intro e he
  have hp : 0 < 2-X.P₀.γ := by linarith [hX.g2]
  filter_upwards [h.old.top.eventually (small_pow hp 4 (half_pos he)),
    h.old.top.eventually_gt_atTop 0, lat] with n z hn q
  have b := (h.old.pri n).same
  have f1 : 0 < (c n).P.p₁ := by rw [b.2.2.2.2.2.1]; exact hX.g12.1
  have u := flux_err (T := ⟨f,j,k,l⟩) (density h n) q hk hl
  have v : amp (c n).P ⊤ (c n).D * (c n).D^2 = (c n).D^(2-X.P₀.γ) := by
    rw [amp_top _ f1 _ hn,b.2.1,← Real.rpow_two,← Real.rpow_add hn]
    ring_nf
  have p := Real.rpow_pos_of_pos hn (2-X.P₀.γ)
  dsimp only [Case.a]
  rw [Real.dist_eq,sub_zero,abs_div,v,abs_of_pos p,div_lt_iff₀ p]
  rw [Real.rpow_zero,mul_one] at z
  exact (u.trans z).trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) p)

#print axioms surface
#print axioms flux_lim
end FH.W8
