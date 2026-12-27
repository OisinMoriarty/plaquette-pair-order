/-
FH.BP_Fees. The disjoint balls pay for every flag reward. On full edges retain one extra exponential factor per edge beyond the tilt.
-/
import FH.BP_Free
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {b : Fin 3 → ℝ} {r₀ Λ g : ℝ} {Fl : List Flag} {G : Graph}

def reward (Fl : List Flag) : ℝ := (Fl.map fun F => F.rho * F.r ^ (3/2:ℝ)).sum

theorem reward_le (r1 : 1 ≤ r₀) (dl : Q.s ^ (-P.δ) ≤ 1)
    (hf : FlagsOk P r₀ Q.s Q Fl) : reward Fl ≤ Q.vol := by
  classical
  have v0 := vol_nn Q
  unfold reward
  have h := BR.pack (Finset.univ : Finset (Fin Fl.length)) (fun i => (Fl.get i).x) (fun i => 16 * (Fl.get i).r) (fun _ => 1) (B.boxSet Q) (fun _ => 1)
    (fun i _ => by have := (hf.scale _ (Fl.get_mem i)).1; linarith)
    (fun i _ j _ hne => by
      have hd := hf.disj
      rw [List.pairwise_iff_get] at hd
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact hd i j h'
      · exact (hd j i h').symm)
    (fun i _ => hf.inside _ (Fl.get_mem i)) (fun _ _ _ _ => le_rfl)
  simp only [one_mul, lintegral_one, Measure.restrict_apply_univ, BR.boxSet_vol] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := (hf.scale _ (Fl.get_mem i)).1; have : 0 ≤ (Fl.get i).r := by linarith
                                                    positivity), ENNReal.ofReal_le_ofReal_iff v0] at h
  rw [show (Fl.map fun F => F.rho * F.r ^ (3 / 2 : ℝ)).sum = ∑ i : Fin Fl.length, (Fl.get i).rho * (Fl.get i).r ^ (3 / 2 : ℝ) by
    rw [← List.sum_ofFn]; congr 1; conv_lhs => rw [← List.ofFn_get Fl]
    rw [List.map_ofFn]; rfl]
  refine (Finset.sum_le_sum fun i _ => ?_).trans h
  have q1 := (hf.scale _ (Fl.get_mem i)).1
  obtain ⟨q2, q3⟩ := hf.coef _ (Fl.get_mem i)
  have q4 : 1 ≤ (Fl.get i).r := by linarith
  have q5 := BR.r32_le q4
  have q6 : 0 ≤ (Fl.get i).r ^ 3 := by positivity
  calc _ ≤ 2 * (Fl.get i).r ^ 3 := mul_le_mul (by linarith) q5 (by positivity) (by norm_num)
    _ ≤ _ := by nlinarith

open Classical in
def price (Q : Box) (G : Graph) := ∑ e, if Full Q G e then (G.edge e).charge else (0:ℝ)

open Classical in
theorem price_ge (hG : FH.GraphOk Q G) (hb : n3 b ≤ 1) (L : 26 ≤ Λ)
    (dl : Q.s ^ (-P.δ) ≤ 1) (ch : ∀ i, Λ - Q.s ^ (-P.δ) ≤ (G.edge i).charge) :
    edgeX Q 1 G (fun _ => b) + nFull Q G ≤ price Q G := by
  refine (add_le_add (edgeX_leF hG hb) le_rfl).trans ?_
  have e : (nFull Q G:ℝ) = ∑ i, if Full Q G i then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [nFull]
  unfold price
  rw [e,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · linarith only [ch i,L,dl]
  · simp

def fee (Q : Box) (G : Graph) (Fl : List Flag) (g : ℝ) (b : Fin 3 → ℝ) : ℝ≥0∞ :=
  E (-price Q G + reward Fl) * er (g ^ nSrc Q G * Real.exp (edgeX Q 1 G fun _ => b))

theorem fee_le (hG : FH.GraphOk Q G) (hb : n3 b ≤ 1) (L : 26 ≤ Λ)
    (dl : Q.s ^ (-P.δ) ≤ 1) (ch : ∀ i, Λ - Q.s ^ (-P.δ) ≤ (G.edge i).charge)
    (r1 : 1 ≤ r₀) (hf : FlagsOk P r₀ Q.s Q Fl) (hg : 0 ≤ g) (h1 : g ≤ 1) :
    fee Q G Fl g b ≤ E (Q.vol - nFull Q G) := by
  have p := price_ge hG hb L dl ch
  have r := reward_le r1 dl hf
  have e : er (g ^ nSrc Q G * Real.exp (edgeX Q 1 G fun _ => b)) ≤ E (edgeX Q 1 G fun _ => b) :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hg h1))
  refine (mul_le_mul_left' e _).trans ?_
  rw [← E_add]
  exact E_le (by linarith only [p,r])

#print axioms fee_le
end FH.BP
