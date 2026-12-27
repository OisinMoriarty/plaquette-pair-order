import FH.H22_Live
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

open FHE
theorem last_lim {a : ℕ → ℝ} {J : ℕ → ℕ} {w : ℕ → Flux} {l : Flux}
    (hα : 0 < α) (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hj : Tendsto J atTop atTop) (h15 : ∀ n, E15a α (a n) 1 (J n) (w n))
    (hlim : ∀ j P, Tendsto (fun n => w n j P) atTop (𝓝 (l j P)))
    (hw : ∀ n, FHE.Additive (w n)) (hl : FHE.Additive l) (h14 : FHE.E14 α 1 l)
    {f : Vec → ℝ} (g : Smooth f) :
    Tendsto (fun n => FHE.pairJ (w n) (J n) f) atTop
      (𝓝 (limUnder atTop fun j => FHE.pairJ l j f)) := by
  obtain ⟨ψ,L,hL,he⟩ := smooth_lip g
  simp_rw [←pairJ_congr he]
  obtain ⟨y,hy⟩ := lim_exists hα hl h14 hL
  rw [hy.limUnder_eq,Metric.tendsto_nhds]
  intro ε e
  have t : Tendsto (fun j : ℕ =>
      Cal α * L * (1 * 2 ^ (-((1 + α) * j / 2)) + 1 * 1 * 2 ^ (-(α * j)))) atTop (𝓝 0) := by
    simpa using ((decay' hα).add (decay hα)).const_mul (Cal α*L)
  have q : 0 < ε/3 := by positivity
  obtain ⟨j,h1,h2⟩ := ((t.eventually (gt_mem_nhds q)).and
    (Metric.tendsto_nhds.mp hy (ε/3) q)).exists
  filter_upwards [Metric.tendsto_nhds.mp (pairJ_lim hlim j ψ) (ε/3) q,
    hj.eventually_ge_atTop j,ha0.eventually (gt_mem_nhds one_pos)] with n d u v
  have a1 := tele hα (ha n) zero_le_one (hw n) u
    (fun _ a => level_min (ha n) (h15 n) a) hL
  rw [Real.sqrt_one] at a1
  have a2 : |FHE.pairJ (w n) (J n) ψ - FHE.pairJ (w n) j ψ| < ε/3 := by
    refine (a1.trans ?_).trans_lt h1
    have x := (Cal_pos hα).le
    have z := hL.nn
    gcongr
  rw [Real.dist_eq] at h2 d ⊢
  rw [abs_lt] at h2 d a2 ⊢
  constructor <;> linarith

#print axioms last_lim
end FH.H22
