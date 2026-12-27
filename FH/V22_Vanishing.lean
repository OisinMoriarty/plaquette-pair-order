/- The disjoint reserves cost o(a² |Q|) by 4 γ²/(3 p₁) < κ₁. -/
import FH.V22_Reweight
import FH.V22_NegPower
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

theorem gain (hf : X.Ok) : -(3 * power (XF X Cs ps) / 2) <
    -(XF X Cs ps).P₀.γ + -(XF X Cs ps).P₀.γ := by
  have hγ : 0 < X.X.P₀.γ := hf.gpos
  have p := hf.x.g12.1
  have a := (div_lt_iff₀ (by positivity : 0 < 3 * X.X.P₀.p₁)).mp hf.x.g5.2.1
  change -(3 * (X.X.κ₁ * X.X.P₀.p₁ / X.X.P₀.γ) / 2) < -X.X.P₀.γ + -X.X.P₀.γ
  field_simp
  linarith

theorem cut_cube (h : 0 < c.D) (Y : Fixd) :
    (cut Y c ^ 3)⁻¹ = 8 * c.D^(-(3 * power Y / 2)) := by
  rw [cut,mul_pow,←Real.rpow_natCast (c.D^(power Y / 2)) 3,←Real.rpow_mul h.le,
    mul_inv,Real.rpow_neg h.le]
  norm_num
  rw [show power Y / 2 * 3 = 3 * power Y / 2 by ring]

theorem cut_large (hf : X.Ok) (a : FH.U.Sq rk (XF X Cs ps) cs) :
    ∀ᶠ n in atTop, 1 ≤ cut (XF X Cs ps) (cs n) := by
  have p := (power_lt (Cs:=Cs) (ps:=ps) hf).1
  filter_upwards [a.top.eventually ((tendsto_rpow_atTop (half_pos p)).eventually_ge_atTop 2)]
    with n hn
  unfold cut
  linarith

theorem extra_vanishes (hf : X.Ok) (a : FH.U.Sq rk (XF X Cs ps) cs) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w, FH.U.WitOk rk w (cs n) 1 →
      extra (XF X Cs ps) (cs n) w ≤ (primary (cs n))^2 * w.Q.vol * ε := by
  let Y := XF X Cs ps
  have g := little (gain (Cs:=Cs) (ps:=ps) hf) one_pos e 8
  filter_upwards [a.top.eventually g,a.top.eventually_gt_atTop 1,cut_large hf a] with n l hd b w hw
  let t := cut Y (cs n)
  have d : 0 ≤ (cs n).P.δ := by rw [same_δ (a.pri n).same];exact (del hf).le
  have x : ∀ f ∈ dropped t w, t^2 ≤ f.r := by
    intro f h
    exact (not_le.mp (by simpa [keepTrial] using (List.mem_filter.mp h).2 : ¬f.r ≤ t^2)).le
  refine (reserve (flags_sub hw.flags List.filter_sublist) hd.le d b x).trans ?_
  rw [div_eq_mul_inv,cut_cube (by linarith),primary,(a.pri n).same.2.1,sq,
    ←Real.rpow_add (show 0 < (cs n).D by linarith)]
  rw [one_mul] at l
  linarith only [mul_le_mul_of_nonneg_right l (volume_nn w.Q)]

#print axioms extra_vanishes
end FH.V22
