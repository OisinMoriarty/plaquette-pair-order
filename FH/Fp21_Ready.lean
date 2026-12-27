/-
FH.Fp21_Ready. All thresholds precede the sequence, the ratios and the test field.
-/
import FH.Fp21_Fee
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

structure Data (rk : RankRule) (X : FHG.Fix3) (Cs ps Cb C₀ K t : ℝ) : Prop where
  tools : Tools rk
  ok : X.Ok
  good : FixOk (XF X Cs ps)
  win : Window rk X Cs ps Cb C₀ K
  low : 256 ≤ t
  reserve : ∀ c, Fitted rk (XF X Cs ps) t c → ∀ b, B10 c.P c.D c.H b →
    Reserve rk X Cs ps c b (shield X.X.P₀)
  arr : ∀ cs : ℕ → Case, Tendsto (fun n => (cs n).D) atTop atTop →
    ∀ᶠ n in atTop, Fitted rk (XF X Cs ps) t (cs n) → Arrives rk X.X.d (cs n)

theorem data (k : Tools rk) (hx : X.Ok) (hc : 0 < Cs) (hp : 0 < ps)
    (win : Window rk X Cs ps Cb C₀ K) (h17 : FH.U.F_17cv rk (XF X Cs ps)) :
    ∃ t, Data rk X Cs ps Cb C₀ K t := by
  have hy := XF_ok hx hc hp
  obtain ⟨a,h⟩ := admission hy h17
  obtain ⟨v,w⟩ := reserve_early hx hc hp (shield_nn X.X.P₀) rk
  refine ⟨max 256 (max a v),k,hx,hy,win,le_max_left _ _,?_,?_⟩
  · intro c f b hb
    have hf := f.down (le_trans (le_max_right a v) (le_max_right _ _))
    exact w c hf.prior f.ran f.rate f.one b hb
  · intro cs top
    filter_upwards [h cs top] with n m f
    exact m (f.down (le_trans (le_max_left _ _) (le_max_right _ _)))

structure Ready (rk : RankRule) (X : FHG.Fix3) (Cs ps Cb C₀ K : ℝ) (c : Case)
    (b : Fin 3 → ℝ) : Prop where
  res : Reserve rk X Cs ps c b (shield X.X.P₀)
  setup : Setup rk X Cs ps c Cb C₀ K (c.D/2)
  arr : Arrives rk X.X.d c
  wide : 2048 ≤ X.X.d*c.D
  fee : face X Cs ≤ c.D
  high : 65536 ≤ c.D

theorem prepare (d : Data rk X Cs ps Cb C₀ K t) (h : FH.U.Sqv rk (XF X Cs ps) t cs)
    (sm : Small (XF X Cs ps) z a) (f : Fraction cs a ss) :
    ∀ᶠ n in atTop, Ready rk X Cs ps Cb C₀ K
      (sub (XF X Cs ps) (cs n) (ss n)) (V22.scale (cs n) z) := by
  let ds := fun n => sub (XF X Cs ps) (cs n) (ss n)
  have hd := h.old.top
  have ht := f.top hd sm.1
  filter_upwards [ht.eventually_ge_atTop 65536,ht.eventually_ge_atTop (face X Cs),
    (ht.const_mul_atTop d.ok.x.dd.1).eventually_ge_atTop 2048, d.arr ds ht,
    hd.eventually (field d.good sm),hd.eventually_ge_atTop 0,f.bounds hd sm.1]
    with n hs hw hz ar nf hn hi
  have up := hi.2.trans (mul_le_of_le_one_left hn sm.2.1)
  have pr := fitting d.good (h.pri n) (by linarith : 1 ≤ ss n) up
  have b := nf (cs n) rfl (h.pri n).old.same (ss n) (by linarith) hi.2
  have hg : X.X.cgap ≤ 1/4 := d.ok.x.gap.2.trans (min_le_right _ _)
  refine ⟨d.reserve _ pr _ b,?_,ar pr,hz,hw,hs⟩
  apply in_window d.ok d.win pr.prior.old (d.low.trans pr.prior.df) pr.ran pr.rate
  · change 1 ≤ ss n/2;linarith
  · change ss n/2 ≤ (1-X.X.cgap)*ss n;nlinarith
  · change ss n/2 ≤ ss n;linarith

#print axioms prepare
end FH.Fp21
