/-
FH.Fp21_Base. Coarse upper price on squares and on the residual rectangles.
-/
import FH.Fp21_Ready
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Y : Fixd} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b z : Fin 3 → ℝ} {i j : ℕ}
variable {D d : ℝ} {R A : Box} {W : Wit}
variable {P : Params} {a t r ε η e ρ κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}
variable {α β σ x m y : ℝ} {ss uu : ℕ → ℝ}

theorem crude (d : Data rk X Cs ps Cb C₀ K t) (h : FH.U.Sqv rk (XF X Cs ps) t cs)
    (sm : Small (XF X Cs ps) z a) (f : Fraction cs a ss)
    (hb : 0 < β) (g : Fraction cs β uu) :
    ∀ᶠ n in atTop, uu n ≤ ss n →
      ∀ V : Box, Large V (uu n/2) → ∀ G,
      let c := sub (XF X Cs ps) (cs n) (ss n)
      Bound rk c G (fixed c.P G (V22.scale (cs n) z)) V (uu n)
        (((cs n).P.p + volumeRate (cs n)*reserveM X Cb z)*V.vol) := by
  have hd := h.old.top
  have ht := g.top hd hb
  have hu : Tendsto (fun n => uu n/2) atTop atTop := by
    exact (ht.const_mul_atTop (show (0:ℝ)<1/2 by norm_num)).congr (fun n => by ring)
  filter_upwards [prepare d h sm f,hu.eventually (sheet_limit d.ok C₀ K),
    raw_price h.old d.ok (show 0 < β/4 by positivity) Cb z,
    g.bounds hd hb,f.bounds hd sm.1,hd.eventually_ge_atTop 0]
    with n p k l lo up pos le V hv G
  have hd' : ss n ≤ (cs n).D := up.2.trans (mul_le_of_le_one_left pos sm.2.1)
  have hw : 0 < uu n/2 := zero_lt_one.trans_le ((mesh_one 0).trans k.1)
  have r := p.res
  have su := p.setup.smaller hw (by change uu n/2 ≤ ss n/2;linarith)
  have tilt := field_at r.prior r.tilt
  have ti := tilt_down d.ok hw (by change uu n/2 ≤ ss n;linarith) tilt
  have c := sheet_cash su k.2 k.1 (by linarith : uu n/2 ≤ uu n) hv ti G
  exact c.mono (mul_le_mul_of_nonneg_right
    (l (uu n/2) hw (by linarith [lo.1]) (by linarith)) (volume_nn _))

theorem base (d : Data rk X Cs ps Cb C₀ K t) (h : FH.U.Sqv rk (XF X Cs ps) t cs)
    (sm : Small (XF X Cs ps) z a) (f : Fraction cs a ss)
    (hy : 0 ≤ y) (he : 0 < η) :
    ∀ᶠ n in atTop, Cubes rk (sub (XF X Cs ps) (cs n) (ss n)) (V22.scale (cs n) z) (ss n)
      ((cs n).P.p + volumeRate (cs n)*(y+η+reserveM X Cb z*speed^0)) := by
  filter_upwards [crude d h sm f sm.1 f,(f.top h.old.top sm.1).eventually_ge_atTop 1024]
    with n k hd Q hc hs G
  refine (k le_rfl Q (RiskF.cube hc hs hd).1 G).mono
    (mul_le_mul_of_nonneg_right ?_ (volume_nn _))
  rw [pow_zero,mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))

#print axioms crude
#print axioms base
end FH.Fp21
