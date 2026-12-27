/- A measurable majorant for the cold lateral failure, uniform in the
   tile level and the boundary offset. -/
import FH.J33_Cold
import FH.J33_Axis
import FH.J33_Price
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J33
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}


lemma lateral (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (h : q ∈ slots k j) (o : Site)
    (f : (tile q).f.temporal = false) (p : 0 < H)
    (thr : 0 ≤ threshold S.P Q.L1) :
    Proxy S b Q lam k s.hk cp o q
      (bound (coeff U H (tol S.P)) (Q.s^S.P.σ) a (radius Q.s k j)) := by
  let r := radius Q.s k j
  let η := tol S.P
  let M := Q.s^S.P.σ
  let n := nstrip η M
  obtain ⟨u,y,_⟩ := tolerance s
  obtain ⟨hp,sc,hc⟩ := strips u y (power s)
  obtain ⟨z₁,z₂,_⟩ := coeffs s.up p u
  have rp : 0 < r := by unfold r; linarith [(J23.setup s l h).1]
  by_cases w : r ≤ n
  · exact flag_unit (small a u y (power s) z₁ rp w)
  let d := r/n
  have np : 0 < (n:ℝ) := by exact_mod_cast hp
  have wd : 1 ≤ d := (le_div_iff₀ np).mpr (by linarith)
  have rd : (n:ℝ)*d = r := mul_div_cancel₀ _ np.ne'
  obtain ⟨i₀,z⟩ := across s l h f
  have inner : In Q k cp o (pin Q k q) :=
    fun i _ ht => J23.sub_margin (J23.inner s l h o i ht)
      ((by norm_num : (0:ℝ) ≤ 2).trans s.room.width)
  have cost := (J30.pay s u y z (J23.radius_le s.room.1.le _ _)
    inner wd rd hp).mul (er (1/(tol S.P*r^2))) ENNReal.ofReal_ne_top
  refine ⟨fun i t ℓ => er (1/(tol S.P*r^2)) *
    settled S.P (pin Q k q) i₀ η d n lam (plot Q k cp o i t) ℓ,
    fun _ _ _ _ => measurable_const.mul (settled_meas _ _ _ _ _ _ _ _ _ _),?_,?_⟩
  · refine cost.mono (fun _ _ _ => le_rfl) ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (J33.main a u y (power s) s.up z₂ rp hc)
  · intro i t _ ℓ ok reg V W nt
    have v : 3*(Q.L1:ℝ)^(2*S.P.σ) ≤ tol S.P*n := by
      rw [s.cube.s1,power2 s.room.1.le]; exact sc
    exact cold (J23.grid_contact s l h o i t) f (J23.rel Q k cp q o i t).symm
      nt ok reg thr (width h V) z rd wd v u lam

end FH.J33
#print axioms FH.J33.lateral
