/-
FH.Fp21_Border. Propagate the cube bound at an arbitrarily finer fixed fraction to the entire frame.
-/
import FH.Fp21_Base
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

theorem rescale (h : Cubes rk (sub Y c s) b s x) (t : ℝ) : Cubes rk (sub Y c t) b s x := by
  intro Q hc hs G hg
  exact h Q hc hs G ⟨hg.graph,hg.edge,hg.price,hg.mv⟩

theorem Edges.raise (h : Edges rk c b x) (hxy : x ≤ y) : Edges rk c b y :=
  fun Q hq G => (h Q hq G).mono (mul_le_mul_of_nonneg_right hxy (volume_nn Q))

theorem paving (hc : Paper rk c) (hd : 0 < c.D) {n : ℕ} (hn : 1 ≤ (n:ℝ))
    (nd : b₀ ∣ n) (hs : (n:ℝ) ≤ c.D/32) (hx : 0 ≤ x) (hm : 0 < M) (hv : 0 ≤ v)
    (h₁ : toll c.P ≤ v*(ε/2)*n) (h₂ : 192*M*(n/c.D) ≤ ε/2)
    (sharp : Cubes rk c b n (c.P.p + v*x))
    (raw : ∀ V : Box, Large V (n/2:ℝ) → ∀ G,
      Bound rk c G (fixed c.P G b) V n ((c.P.p+v*M)*V.vol)) :
    Edges rk c b (c.P.p+v*(x+ε)) := by
  have hp := zero_lt_one.trans_le hn
  refine (pave hc hd hn nd hs (le_add_of_nonneg_right (mul_nonneg hv hx))
    (mul_nonneg hv hm.le) sharp ?_).raise ?_
  swap
  · have u := (div_le_iff₀ hp).mpr h₁
    linarith only [u,mul_le_mul_of_nonneg_left h₂ hv]
  · intro V h G
    have l : (n:ℝ)/2 ≤ n := by linarith
    exact raw V ⟨l.trans h.1,l.trans h.2.1,l.trans h.2.2⟩ G

def Iter (rk : RankRule) (Y : Fixd) (cs : ℕ → Case) (z : Fin 3 → ℝ) (x : ℝ) :=
  ∀ a, Small Y z a → ∀ ss, Fraction cs a ss →
    ∀ᶠ n in atTop, Cubes rk (sub Y (cs n) (ss n)) (V22.scale (cs n) z) (ss n)
      ((cs n).P.p+volumeRate (cs n)*x)

theorem border (d : Data rk X Cs ps Cb C₀ K t) (h : FH.U.Sqv rk (XF X Cs ps) t cs)
    (sm : Small (XF X Cs ps) z a) (f : Fraction cs a ss)
    (hx : 0 ≤ x) (he : 0 < ε) (ih : Iter rk (XF X Cs ps) cs z x) :
    ∀ᶠ n in atTop, Edges rk (sub (XF X Cs ps) (cs n) (ss n)) (V22.scale (cs n) z)
      ((cs n).P.p + volumeRate (cs n)*(x+ε)) := by
  have hm := M_pos d.ok Cb z
  obtain ⟨β,hb,hl,sl⟩ := room sm.1 he hm
  have hd := h.old.top
  have g := rounded hd hb
  have h₀ := toll_late d.good h.old (show 0 < β/2 by positivity)
    (show 0 < ε/2 by positivity) (toll X.X.P₀)
  filter_upwards [prepare d h sm f,ih β (sm.down d.good hb hl) _ g,
    crude d h sm f hb g,h₀,(g.top hd hb).eventually_ge_atTop 1,
    f.bounds hd sm.1,g.bounds hd hb,hd.eventually_gt_atTop 0]
    with n p z₁ z₂ z₃ hu fa fb hp
  obtain ⟨l,m⟩ := sl _ _ _ hp fa.1 fb.2
  let u := tile β (cs n).D
  have e : b₀ ∣ u := dvd_mul_right _ _
  have hs : 0 < ss n := by linarith
  refine paving p.setup.paper hs hu e l hx hm (sq_nonneg _) ?_ m (rescale z₁ (ss n))
    (z₂ (by linarith))
  rw [p.setup.toll_eq]
  exact z₃ _ fb.1

#print axioms border
end FH.Fp21
