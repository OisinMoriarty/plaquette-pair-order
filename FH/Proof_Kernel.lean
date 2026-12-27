/-
Disintegrate the unmarked torus kernel into interior free labels and seam letters,
with the latter summed inside the time integral.
-/
import FH.Proof_Labels
import FH.R6_KerM
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}


abbrev SeamW (Q : Box) (J d : ℕ) [NeZero d] :=
  {u : Pl d → Letter // ∀ x, ¬ seam Q J x → u x = .e}

variable {n : ℕ}

def label (V : CbB d J) (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) :
    Lin V.1 J d :=
  ⟨⟨n,w.1,fun i => redE0 d (ev i)⟩,w.2,fun i => red_inside d (ev i)⟩

def linEquiv (V : CbB d J) :
    (Σ n : ℕ, (Fin n → Ev0 V.1) × SeamW V.1 J d) ≃ Lin V.1 J d where
  toFun c := label V c.2.1 c.2.2
  invFun c := ⟨c.1.1,fun i => (labelEquiv V).symm ⟨c.1.2.2 i,c.2.2 i⟩,⟨c.1.2.1,c.2.1⟩⟩
  left_inv := by
    rintro ⟨n,ev,w⟩
    change Sigma.mk n ((fun i => (labelEquiv V).symm (labelEquiv V (ev i))),w) =
      (⟨n,ev,w⟩ : Σ k : ℕ, (Fin k → Ev0 V.1) × SeamW V.1 J d)
    simp
  right_inv := by
    rintro ⟨⟨n,w,ev⟩,hw,he⟩
    have eq : (fun i => redE0 d ((labelEquiv V).symm ⟨ev i,he i⟩)) = ev := by
      funext i
      exact congrArg Subtype.val ((labelEquiv V).apply_symm_apply ⟨ev i,he i⟩)
    apply Subtype.ext
    change (⟨n,w,fun i => redE0 d ((labelEquiv V).symm ⟨ev i,he i⟩)⟩ :
      Σ k : ℕ, (Pl d → Letter) × (Fin k → EvT d)) = ⟨n,w,ev⟩
    rw [eq]

def joined (V : CbB d J) (e : ExB d J) (ev : Fin n → Ev0 V.1)
    (w : SeamW V.1 J d) (t : Fin n → ℝ) : Hs d := glu V.1 ∅ e (label V ev w) t

def torWeight (P : Params) (g : ℝ) (V : CbB d J) (e : ExB d J)
    (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) (t : Fin n → ℝ) : ℝ≥0∞ :=
  Kf P g V.1 (fun _ => 1) e (joined V e ev w t)

theorem local_meas (P : Params) (g : ℝ) (Q : Box) (e : ExB d J)
    (c : Lin Q J d) :
    Measurable fun t => Kf P g Q (fun _ => 1) e (glu Q ∅ e c t) := by
  have me : Measurable fun _ : Fin c.1.1 → ℝ => e := measurable_const
  have m := (glu_meas (d:=d) (J:=J) Q ∅ c).comp (me.prodMk measurable_id)
  have h := (Kf_meas (J:=J) (d:=d) P g Q (H:=fun _ => 1) measurable_const).comp
    (me.prodMk m)
  exact h

theorem tor_meas (P : Params) (g : ℝ) (V : CbB d J) (e : ExB d J)
    (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) : Measurable (torWeight P g V e ev w) := by
  exact local_meas P g V.1 e (label V ev w)

theorem tor_mass (P : Params) (g : ℝ) (V : CbB d J) (e : ExB d J) (h : Rok V.1 e) :
    kerC P g V.1 ∅ e Set.univ =
      ∑' n : ℕ, ∑' ev : Fin n → Ev0 V.1,
        ∫⁻ t in Ti V.1 J n, ∑' w, torWeight P g V e ev w t := by
  classical
  have hk := ker_lint P g V.1 ∅ e (H:=fun _ => 1) measurable_const
  rw [lintegral_one,if_pos h,← (linEquiv V).tsum_eq,ENNReal.tsum_sigma'] at hk
  refine hk.trans (tsum_congr fun n => ?_)
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun ev => ?_
  rw [lintegral_tsum fun w => (tor_meas P g V e ev w).aemeasurable]
  rfl

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.tor_mass
