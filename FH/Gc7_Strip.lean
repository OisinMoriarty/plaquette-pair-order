/-
FH.Gc7_Strip. Reference wall estimates at all admissible time faces.
-/
import FH.Gc7_Num
import FH.F_Cite3
import FH.F8_Transfer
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
variable {X : FHG.Fixd} {T : ℝ≥0∞}
theorem stripZo (h : FHG.Unrestr Q (FH.strip lam)) :
    FHG.Zw rk P g 0 Φ ext Q (FH.strip lam) FHG.Graph.empty H [] (fun _ => 1) =
    FHG.Zo P g 0 Φ ext Q lam := by
  rw [FH.F8.zw_open _ _ _ _ _ _ _ _ h]
  have a : (FH.strip lam).timed = lam.timed := by
    simp [FH.strip,Record.timed,Function.comp_def]
  unfold FHG.Zo FHG.ZoF
  rw [a]
  rfl

theorem strip_upper (p : FHGR.U.AssertP rk X P a r Φ u)
    (hc : Q.IsCube) (hs : Q.s = u) (h0 : er (cstar P * u ^ P.ξ₁) ≤ H)
    (h9 : FHG.B9 P u H T) (ha : FHG.Adm P H Q lam) (he : FHGR.U.ExtOk ext Q lam) :
    mass Q (fixed P (gOf T) (FHG.PhiOnM Φ Q ext []) Q lam) ≤
    E (P.p*Q.vol + X.C₂ * u ^ (2 + P.σ)) := by
  have hu : 0 < u := hs ▸ hc.2.2.2 ▸ Q.hlen
  have h10 : FHG.B10 P u H 0 := by
    unfold FHG.B10
    rw [show FHG.n3 0 = 0 by simp [FHG.n3]]
    exact le_min (by positivity) (mul_nonneg (by positivity)
      (le_trans (by positivity) (le_max_left (u ^ (-P.γ)) _)))
  have eg : FHGR.U.GraphOk Q FHG.Graph.empty :=
    ⟨⟨fun e => e.elim0, fun e => e.elim0, fun e => e.elim0, fun v => v.elim0, fun v => v.elim0,
      fun v => v.elim0, fun v => v.elim0, fun v => v.elim0⟩, fun v => v.elim0, fun v => v.elim0, fun i => i.elim0⟩
  have u1 : FHG.Unrestr Q (FH.strip lam) := FH.strip_unrestr ha
  have e1 : FHGR.U.ExtOk ext Q (FH.strip lam) := by
    cases ext with
    | open_ => trivial
    | cond h m => exact ⟨⟨he.1.out, he.1.lo⟩,he.2⟩
  have a := p Q H T 0 (FH.strip lam) ext FHG.Graph.empty [] hc hs h0 h9 h10 u1 e1 eg
    (fun i => i.elim0) ⟨by simp,by simp,by simp,by simp,by simp⟩
  rw [stripZo u1,show FHG.n3 0 = 0 by simp [FHG.n3],zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_mul,add_zero] at a
  rw [fixed_mass]
  exact FH.upper_exp a

theorem strip_lower (p : FHGR.U.LowerAt P Φ C u)
    (hc : Q.IsCube) (hs : Q.s = u) (h0 : er (cstar P * u ^ P.ξ₁) ≤ H)
    (hl : 0 ≤ l) (h9 : FHG.B9 P u H (er l)) (ha : FHG.Adm P H Q lam) (he : FHGR.U.ExtOk ext Q lam) :
    E (P.p*Q.vol - C * TT P H u - l * (netCount Q lam).natAbs) ≤
    mass Q (fixed P (gOf (er l)) (FHG.PhiOnM Φ Q ext []) Q lam) := by
  rw [fixed_mass]
  exact FHGR.low_er hl (p Q H (er l) lam ext hc hs h0 h9 ha he)
#print axioms strip_upper
#print axioms strip_lower
end FH.Gc7
