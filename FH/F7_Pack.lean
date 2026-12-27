/-
FH.F7_Pack. Filter the large flags, raise every remaining coefficient and retain the three-dimensional packing bound.
-/
import FH.F7_Edges
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F7
open FH FH.U FH.BP FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {rk₀ : B.RankRule} {F : Flag} {Fl : List Flag}
    {b : Fin 3 → ℝ} {g s r₀ d : ℝ} {H : ℝ≥0∞}

def load (Fl : List Flag) := (Fl.map fun F => F.r^(3/2:ℝ)).sum
def bulk (Fl : List Flag) := (Fl.map fun F => F.r^3).sum

theorem load_nn (h : FlagsOk P r₀ s Q Fl) (h0 : 0 ≤ r₀) : 0 ≤ load Fl := by
  apply List.sum_nonneg
  intro v hv
  obtain ⟨F,t,rfl⟩ := List.mem_map.mp hv
  exact Real.rpow_nonneg (h0.trans (h.scale F t).1) _

theorem bulk_le (r1 : 1 ≤ r₀) (hf : FlagsOk P r₀ s Q Fl) : bulk Fl ≤ Q.vol := by
  unfold bulk
  have v0 := vol_nn Q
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
  rw [show (Fl.map fun F => F.r^3).sum = ∑ i : Fin Fl.length, (Fl.get i).r^3 by
    rw [← List.sum_ofFn]; congr 1; conv_lhs => rw [← List.ofFn_get Fl]
    rw [List.map_ofFn]; rfl]
  refine (Finset.sum_le_sum fun i _ => ?_).trans h
  have t : 0 ≤ (Fl.get i).r := (by linarith : 0 ≤ r₀).trans (hf.scale _ (Fl.get_mem i)).1
  linarith only [pow_nonneg t 3]

def fits (P : Params) (s : ℝ) (F : Flag) := decide (F.r ≤ (3/4*s)/P.K)
def fresh (P : Params) (s d : ℝ) (Fl : List Flag) := (Fl.filter (fits P s)).map (raiseF d)

theorem fresh_ok (h : FlagsOk P r₀ s Q Fl) (hd : 0 ≤ d)
    (e : s^(-P.δ) + d ≤ (3/4*s)^(-P.δ)) : FlagsOk P r₀ (3/4*s) Q (fresh P s d Fl) := by
  have f : ∀ i ∈ fresh P s d Fl, ∃ x ∈ Fl, x.r ≤ 3/4*s/P.K ∧ i = raiseF d x := by
    intro i hi
    obtain ⟨x,hx,xx⟩ := List.mem_map.mp hi
    obtain ⟨hx,a⟩ := List.mem_filter.mp hx
    exact ⟨x,hx,of_decide_eq_true a,xx.symm⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,t,rfl⟩ := f i hi
    exact ⟨(h.scale x hx).1,t⟩
  · intro i hi
    obtain ⟨x,hx,_,rfl⟩ := f i hi
    exact h.inside x hx
  · unfold fresh
    rw [List.pairwise_map]
    exact h.disj.sublist List.filter_sublist
  · intro i hi
    obtain ⟨x,hx,_,rfl⟩ := f i hi
    exact ⟨add_nonneg (h.coef x hx).1 hd,show x.rho+d ≤ _ by linarith [(h.coef x hx).2]⟩
  · intro i hi
    obtain ⟨x,hx,_,rfl⟩ := f i hi
    exact h.law x hx
#print axioms fresh_ok
#print axioms bulk_le
end FH.F7
