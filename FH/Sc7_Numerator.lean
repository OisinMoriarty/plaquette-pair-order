/-
FH.Sc7_Numerator. For each fixed positive C, the marked integral including an extra failed trial is at most exp(-C D³) for sufficiently large screened sides.
-/
import FH.Sc7_Weighted
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g l q C A Λ r₀ ε : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {L : List ℝ} {f : FreeList → ℝ≥0∞} {Φ : MPot} {X : Fixd}
  {ext : ExtM} {rk : RankRule} {G : Graph} {H : ℝ≥0∞} {Fl : List Flag}
open FH.Tm7 (boosted)
theorem numerator [FHGR.U.Item3] (hX : FixOk X) (ho : Often rk X) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ D : ℝ in atTop, ∀ P : Params, SameP X.P₀ P → |P.μ| ≤ 2 → |P.ν| ≤ 6 →
      0 ≤ P.ε₀ → P.ε₀ ≤ 1 →
      ∀ (Q : Box) (H : ℝ≥0∞) (g : ℝ) (y : FHG.Fld) (Φ : MPot) (lam : Record)
        (ext : ExtM) (G : Graph) (Fl : List Flag) (Λ r₀ : ℝ) (e : Flag),
      Tm7.norm P.ε₀ Φ → (∀ x m, Φ ∅ x m = 0) → Q.IsCube → Q.s = D → Q.s/ratio P ≤ e.r → Screened P H e.r →
      0 ≤ g → g ≤ 1 → y.nm ≤ 1/4 → WellFormed Q lam → lam.added = [] → U.GraphOk Q G →
      26 ≤ Λ → 1 ≤ r₀ → (∀ i, Λ - Q.s ^ (-P.δ) ≤ (G.edge i).charge) →
      FlagsOk P r₀ Q.s Q Fl → ∑' ph, e.law ph = 1 → Q.deep e.x (1.3*e.r+17) →
      Zw rk P g y.vec Φ ext Q lam G H Fl (fun fl => FHG.skewF y fl * e.prob rk P H ⟨Q,lam,G,fl,false⟩) ≤
        E (-(C*Q.s^3)) := by
  let A := C + overhead (boosted X.P₀).τ 49
  have a : 0 < A := add_pos hC (overhead_pos (boosted X.P₀).hτ _)
  filter_upwards [ho A a,trial_ev hX A,eventually_ge_atTop 256,
    eventually_ge_atTop (1202*speed (boosted X.P₀).τ)] with D hAvg hT d0 d1 P p mu nu h0 h1 Q H g y Φ lam ext G Fl Λ r₀ e
     hn hz hc hd hr scr g0 g1 hy wf nil gr hΛ r1 ch hf law deep
  subst D
  have light : Light P Q g y.vec Φ ext lam G (gap Q.s) (A*Q.s^3) (slots Q)
      (fun fl => e.prob rk P H ⟨Q,lam,G,fl,false⟩) := by
    intro n ts ev s av ne cheap
    obtain ⟨ok,⟨v,r,_⟩,_⟩ := FH.Fin.weight_ne ne
    apply hT P H e p hr
    exact hAvg P H Q G lam e ⟨n,ts,ev⟩ p hc rfl hr scr wf nil gr law deep
      ⟨ok,v,r⟩ ⟨s,av,cheap⟩
  have d2 : 2 ≤ Q.s := by linarith
  have sp := speed_pos (boosted P).hτ
  have r : (boosted P).τ = (boosted X.P₀).τ := by simp [boosted,p.1]
  have k := weighted mu nu g0 g1 hy hc h0 h1 hn hz (gap_pos (by linarith : 0 < Q.s))
    (show 0 < speed (boosted P).τ*Q.s^2 by positivity)
    (slot_small hc d2 (boosted P).hτ (by rw [r]; exact d1))
    (damping hc d0 (Tm7.fields hy).1 (boosted P))
    gr.toGraphOk hΛ (delta hX p (by linarith)) ch r1 hf
    (fun _ => U.prob_le_oneF _ _ _ _ _) light rk H
  refine k.trans (E_le ?_)
  unfold A
  rw [← r]
  linarith only [over hc d0 (boosted P) 49]

#print axioms numerator
end FH.Sc7
