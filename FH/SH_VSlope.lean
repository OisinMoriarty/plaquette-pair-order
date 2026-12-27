/-
  Use the full contact face of the conjugate. On each laminate all
  limiting slopes have the same supporting affine function, so no
  a priori estimate on the realized volume fractions is needed.
-/
import FH.SH_VField
import FH.ER_E3
import FH.ER_Misc
import FH.K_D15
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


structure Slope (q : V → ℝ) (M : ℝ) where
  z : V
  v : V
  grad : GradAt q z v
  cap : nE v ≤ M

variable {q : V → ℝ} {c C M : ℝ}
def radius (c C M : ℝ) := 4 * C * (M/c) + 1

theorem contact (h : FHE.E1 q c C) {v : V} (hv : nE v ≤ M) :
    ∃ b, nE b ≤ M/c ∧ v ∈ K.Cm (Slim q b) 3 := by
  obtain ⟨b,hb,hb'⟩ := exists_sub h v
  refine ⟨b,(le_div_iff₀ h.pos).2 ((mul_comm _ _).le.trans (hb'.trans hv)),K.hull_Cm ?_⟩
  rw [← sub_eq_hull h b]
  exact hb

theorem radius_ge (h : FHE.E1 q c C) (hM : 0 ≤ M) : 1 ≤ radius c C M := by
  have := h.pos
  have := h.Cpos
  exact le_add_of_nonneg_left (by positivity)

theorem coord (v : V) (i : Fin 3) : |v i| ≤ nE v := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => v j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem cap_slim (h : FHE.E1 q c C) {b v : V} (hb : nE b ≤ M/c)
    (hv : v ∈ Slim q b) : nE v ≤ radius c C M - 1 := by
  have hC := h.Cpos
  rw [radius,add_sub_cancel_right]
  exact (slim_bd h hv).trans (by gcongr)

theorem near_slope (h : FHE.E1 q c C) {b v : V} (hb : nE b ≤ M/c)
    (hv : v ∈ Slim q b) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Slope q (radius c C M), FHE.sq (v - a.v) ≤ ε ∧
      FHE.conj q a.v ≤ FHE.dot v b - q b + ε := by
  have hv' := hv
  obtain ⟨u,w,g,-,hw⟩ := hv'
  have he : Tendsto (fun n => FHE.conj q (w n)) atTop (𝓝 (FHE.dot v b - q b)) := by
    rw [fenchel h (slim_sub h hv)]
    exact ((E1_conj h).cont.tendsto v).comp hw
  have hr := nE_cont.tendsto v |>.comp hw
  have hcap : nE v < radius c C M := by linarith [cap_slim h hb hv]
  have hlim : Tendsto (fun n => FHE.sq (v - w n)) atTop (𝓝 0) := by
    have z := (sq_cont.tendsto (v-v)).comp (tendsto_const_nhds.sub hw)
    simpa [Function.comp_def,FHE.sq] using z
  obtain ⟨n,hn,h1,h2⟩ := ((hr.eventually_le_const hcap).and
    ((hlim.eventually_le_const hε).and (he.eventually_le_const
      (lt_add_of_pos_right (FHE.dot v b - q b) hε)))).exists
  exact ⟨⟨u n,w n,g n,hn⟩,h1,h2⟩

theorem slope_ne (h : FHE.E1 q c C) (hM : 0 ≤ M) : Nonempty (Slope q (radius c C M)) := by
  obtain ⟨v,hv⟩ := slim_ne h 0
  have hb : nE 0 ≤ M/c := by simp [nE,FHE.sq]; exact div_nonneg hM h.pos.le
  obtain ⟨a,-⟩ := near_slope h hb hv one_pos
  exact ⟨a⟩

#print axioms contact
#print axioms near_slope
#print axioms slope_ne
end FH.QG.SH.VF
