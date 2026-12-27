/-
Interior marked torus gluing. Decompose by free labels and sum over the seam.
-/
import FH.Proof_Zero
import FH.R6_C2
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Marked
open FH.R6 FH.RiskH.Bridge Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {Q : Box} {g : ℝ} {V : CbB d J} {e : ExB d J}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)

def filled (V : CbB d J) (G : Finset (MkB d J)) (e : ExB d J)
    (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) (ts : Fin n → ℝ) : Hs d :=
  glu V.1 G e (label V ev w) ts

def weightTor (P : Params) (g : ℝ) (V : CbB d J) (G : Finset (MkB d J)) (e : ExB d J)
    (H : Hs d → ℝ≥0∞) (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) (ts : Fin n → ℝ) : ℝ≥0∞ :=
  Kf P g V.1 H e (filled V G e ev w ts)

theorem weight_meas (P : Params) (g : ℝ) (V : CbB d J) (G : Finset (MkB d J)) (e : ExB d J)
    {H : Hs d → ℝ≥0∞} (hH : Measurable H) (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) :
    Measurable (weightTor P g V G e H ev w) := by
  let c := label V ev w
  have me : Measurable fun _ : Fin c.1.1 → ℝ => e := measurable_const
  have m := (glu_meas (d:=d) (J:=J) V.1 G c).comp (me.prodMk measurable_id)
  have h := (Kf_meas (J:=J) (d:=d) P g V.1 hH).comp (me.prodMk m)
  exact h

theorem tor_integral (P : Params) (g : ℝ) (V : CbB d J) (G : Finset (MkB d J))
    (e : ExB d J) (h : Rok V.1 e) {H : Hs d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ω : HB d J, H ω.1 ∂kerC P g V.1 G e) =
      ∑' n : ℕ, ∑' ev : Fin n → Ev0 V.1,
        ∫⁻ t in Ti V.1 J n, ∑' w, weightTor P g V G e H ev w t := by
  classical
  have hk := ker_lint P g V.1 G e hH
  rw [if_pos h,← (linEquiv V).tsum_eq,ENNReal.tsum_sigma'] at hk
  refine hk.trans (tsum_congr fun n => ?_)
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun ev => ?_
  rw [lintegral_tsum fun w => (weight_meas P g V G e hH ev w).aemeasurable]
  rfl

theorem filled_perm (V : CbB d J) (G : Finset (MkB d J)) (e : ExB d J)
    (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) (ts : Fin n → ℝ) :
    (acs (filled V G e ev w ts)).Perm (acs e.2.2.1 ++ adds d ev ts ++ unB G) :=
  acs_glu _ _ _ _ _

theorem filled_mem {a : ℝ × Ac d} :
    a ∈ acs (filled V G e ev w ts) ↔ (a ∈ acs e.2.2.1 ∨ a ∈ adds d ev ts) ∨ a ∈ unB G := by
  rw [(filled_perm V G e ev w ts).mem_iff,List.mem_append,List.mem_append]

def Interior (Q : Box) (G : Finset (MkB d J)) : Prop := ∀ z ∈ G, 0 < dep Q z.cell

theorem marks_in (hG : Interior Q G) {a : ℝ × Ac d} (ha : a ∈ unB G) : inA Q J a := by
  obtain ⟨z,hz,he⟩ := mem_unB.mp ha
  exact mark_in he (hG z hz) (dep_in Q)

def srcs (G : Finset (MkB d J)) := (G.filter fun z => z.src ≠ 0).card

theorem unB_amp (P : Params) (g : ℝ) (hG : Interior Q G) :
    ((unB G).map fun a => if inA Q J a then am P g a.2 else 1).prod = g ^ srcs G := by
  rw [unB_prod, srcs, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun z hz => ?_
  cases z with
  | ps x j | ed c nm h => simp [MkB.act,MkB.src]
  | un x u a b s =>
    have ha := marks_in hG (show (u.1, (.inr ([(x,a,b)], some s, decide (s ≠ 0)) : Ac d)) ∈ unB G
      from mem_unB.mpr ⟨.un x u a b s,hz,rfl⟩)
    simp only [MkB.act,MkB.src,Option.elim_some,if_pos ha,am,Option.getD_some]

theorem filled_amp (P : Params) (g : ℝ) (hG : Interior V.1 G) (h : Rok V.1 e)
    (ht : ts ∈ Ti V.1 J n) (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) :
    let ω := filled V G e ev w ts
    (∏ i, if inA V.1 J (ω.2 i,ω.1.2.2 i) then am P g (ω.1.2.2 i) else 1) =
       (∏ i, amplitude P g (ev i).1) * g ^ srcs G := by
  let f := fun a : ℝ × Ac d => if inA V.1 J a then am P g a.2 else (1:ℝ)
  have hj := joined_amp P g h ht ev w
  change (∏ i, f ((joined V e ev w ts).2 i,(joined V e ev w ts).1.2.2 i)) = _ at hj
  change (∏ i, f ((filled V G e ev w ts).2 i,(filled V G e ev w ts).1.2.2 i)) = _
  rw [pr_acs _ f,((joined_perm V e ev w ts).map f).prod_eq] at hj
  rw [pr_acs _ f,((filled_perm V G e ev w ts).map f).prod_eq,List.map_append,
    List.prod_append,hj,unB_amp P g hG]

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.tor_integral
#print axioms FH.RiskH.Marked.filled_amp

