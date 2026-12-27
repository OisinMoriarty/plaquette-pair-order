import FH.SH_PPressure

/-
Take the microscopic field coefficient once per model before all admitted parameters and both window constants.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}

theorem global_window [FHGR.U.Item3] {D : FH.HI.Local} (hD : D.Good) :
    ∃ Cb > 0, ∀ rk : RankRule, FH.U.MeasOk rk → ∀ pref,
    ∀ X : FHG.Fix3, FHGR.U.Adm3 X → X.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0,
    StdAt (FH.P.modelP D pref) Cs ps → ∃ C₀ > 0, ∃ K ≥ 1, Window rk X Cs ps Cb C₀ K := by
  obtain ⟨Cb,hb,aux⟩ := FH.F4.F8_K hD.τpos
  refine ⟨Cb,hb,?_⟩
  intro rk hm pref X hf ht Cs hc ps _ st
  obtain ⟨C0,h0,aux⟩ := aux Cs Cs hc.le hc.le
  have hp : FH.N8.PureBound X.X.P₀.τ ps := FH.N8.pure_model hD pref hf ht st
  obtain ⟨K,hK,cap⟩ := price_length hf.ok
  refine ⟨C0+3,by linarith,K,hK,fun c hpri hd u hu hs price =>
    ⟨hpri,hf.ok,hm,?_,hd,by linarith,hK,hs,price,cap u hu c.H c.Hact price⟩⟩
  intro G b hb Q hQ lam E hw hr
  obtain ⟨hτ,hε,hμ,hν,he⟩ := FH.N8.pok_of_std (X:=XF X Cs ps) hp hpri
  have h : ∀ l, PhiOnM c.Φ Q E G.marks l ≤ c.P.ε₀ * (3 * Q.vol) :=
    fun l => (le_abs_self _).trans (FH.U.phi_boundF hpri.c11 hε hQ E G.marks l)
  have l := (aux _ ⟨hτ.trans ht,hε,hμ,hν,he⟩ _ (g_nonneg c) b Q hb _ _ _ (prescribed hw G) h).1
    lam.wlo lam.whi
  refine (empty_le rk c E Q (show plain lam from fun a ha => (hw a ha).1) G b hr).trans
    (l.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
  have h₁ := mul_nonneg (g_nonneg c) (volume_nn Q)
  have h₂ : 0 ≤ ((Q.L1:ℝ)+Q.L2)*Q.len := by have := Q.hlen; positivity
  unfold FH.F4.bE
  linarith


theorem price_at (hc : FH.U.SPrior rk (XF X Cs ps) c) (h1 : Range c)
    (h2 : B9 c.P c.D c.H c.Hact) :
    FH.F8.Price X c.D c.H c.Hact := by
  have hs : SameP X.X.P₀ c.P := hc.same
  unfold Range at h1
  unfold B9 at h2
  rw [same_cstar hs,same_ξ hs] at h1
  rw [same_δ hs] at h2
  exact ⟨h1,h2⟩

theorem field_at (hc : FH.U.SPrior rk (XF X Cs ps) c) (hb : B10 c.P c.D c.H b) :
    FHG.B10 X.X.P₀ c.D c.H b := by
  have hs : SameP X.X.P₀ c.P := hc.same
  unfold B10 amp at hb
  rw [same_δ hs,hs.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1] at hb
  exact hb

#print axioms global_window
#print axioms price_at
#print axioms field_at
end FH.RiskF
end

/-
Two separate surface powers. The prior sides alone need the σ budget. The bare constants, pin rate and seams all use σ/2.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
variable {F : Tilt G} {m C σ : ℝ}

def tdens (m C C₀ σ u : ℝ) := dens m C σ u + dens 0 C₀ (σ/2) u

def Twin (rk : RankRule) (c : Case) (G : Graph) (F : Tilt G) (j : ℕ) (m C C₀ σ : ℝ) :=
  ∀ i ≤ j, ∀ V : Box, Block V (mesh i) →
    (i = 0 ∨ (V.IsCube ∧ V.L1 = mesh i ∧ V.L2 = mesh i ∧ V.len = mesh i)) →
    Bound rk c G F V (mesh i) (tdens m C C₀ σ (mesh i) * V.vol)

theorem Twin.graded (hc : Paper rk c) (hF : AddVert F) (hmF : IsMeas F)
    (hσ : 0 < σ) (hC : 0 ≤ C) (h₀ : 0 ≤ C₀) (hl : Twin rk c G F j m C C₀ σ) :
    ∀ V : Box, Block V (mesh j) → Bound rk c G F V (mesh j)
      (tdens m C C₀ σ (mesh j) * V.vol + (remC σ C 0 * (mesh j:ℝ)^σ + remC (σ/2) C₀ (toll c.P) * (mesh j:ℝ)^(σ/2)) * score V (mesh j)) := by
  have k := toll_nn c.P
  have hp : 0 < σ/2 := half_pos hσ
  have r := remC_nn hσ hC le_rfl
  have r₀ := remC_nn hp h₀ k
  have at_leaf (i : ℕ) (hi : i ≤ j) (V : Box) (v : Block V (mesh i))
      (e : i = 0 ∨ (V.IsCube ∧ V.L1 = mesh i ∧ V.L2 = mesh i ∧ V.len = mesh i)) :
      Bound rk c G F V (mesh i) (tdens m C C₀ σ (mesh i)*V.vol +
        (remC σ C 0 * (mesh i:ℝ)^σ + remC (σ/2) C₀ (toll c.P) * (mesh i:ℝ)^(σ/2)) * score V (mesh i)) :=
    (hl i hi V v e).mono (le_add_of_nonneg_right (mul_nonneg (by positivity) (score_nn _ _)))
  have recB : ∀ n ≤ j, ∀ V : Box, Block V (mesh n) → Bound rk c G F V (mesh n)
      (tdens m C C₀ σ (mesh n) * V.vol + (remC σ C 0 * (mesh n:ℝ)^σ + remC (σ/2) C₀ (toll c.P) * (mesh n:ℝ)^(σ/2)) * score V (mesh n)) := by
    intro n
    induction n with
    | zero => exact fun h0 V v => at_leaf 0 h0 V v (Or.inl rfl)
    | succ n ih =>
      intro hj V v
      have p := mesh_one n
      have p' := mesh_one (n+1)
      rcases score_alt (mesh_dvd (n+1)) (by linarith) v with a|a
      · exact at_leaf (n+1) hj V v (Or.inr a)
      have eq : (mesh (n+1):ℝ) = 2*(mesh n:ℝ) := by rw [mesh_succ];push_cast;rfl
      have lg : Large V (mesh n) := by
        obtain ⟨a1,a2,a3⟩ := v.lg
        rw [eq] at a1 a2 a3
        exact ⟨by linarith,by linarith,by linarith⟩
      refine (panel_linear hc hF hmF p lg (show (mesh n:ℝ) ≤ mesh (n+1) by linarith)
        (by positivity : 0 ≤ (remC σ C 0 * (mesh n:ℝ)^σ + remC (σ/2) C₀ (toll c.P) * (mesh n:ℝ)^(σ/2)))
        (ih (by omega))).mono ?_
      rw [eq] at a ⊢
      unfold tdens
      linarith only [step_num (m:=m) hσ hC le_rfl p (volume_nn V) a,
        step_num (m:=0) hp h₀ k p (volume_nn V) a]
  exact recB j le_rfl

theorem Twin.dyadic (hc : Paper rk c) (hF : AddVert F) (hmF : IsMeas F)
    (hσ : 0 < σ) (hC : 0 ≤ C) (h₀ : 0 ≤ C₀) (hl : Twin rk c G F j m C C₀ σ)
    (hq : Large Q (mesh j)) (hs : (mesh j:ℝ) ≤ s) :
    Bound rk c G F Q s (tdens m (plainC σ C 0) (plainC (σ/2) C₀ (toll c.P)) σ (mesh j) * Q.vol) := by
  have k := toll_nn c.P
  have hp : 0 < σ/2 := half_pos hσ
  have r := remC_nn hσ hC le_rfl
  have r₀ := remC_nn hp h₀ k
  have p := mesh_one j
  refine (panel_linear hc hF hmF p hq hs
    (by positivity : 0 ≤ (remC σ C 0 * (mesh j:ℝ)^σ + remC (σ/2) C₀ (toll c.P) * (mesh j:ℝ)^(σ/2)))
    (hl.graded hc hF hmF hσ hC h₀)).mono ?_
  have g := score_le (show (0:ℝ) < mesh j by linarith) hq
  unfold tdens
  linarith only [last_num (m:=m) hσ hC le_rfl p (volume_nn Q) g,
    last_num (m:=0) hp h₀ k p (volume_nn Q) g]


#print axioms Twin.dyadic
end FH.RiskF
end

/-
Leaf bounds on the two sides of 3Df/2 for arbitrary H and b in the actual price window.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
theorem bare_half {P : Params} {g : ℝ} (hC : 0 < C₀) (hK : 1 ≤ K) (hX : X.Ok)
    (hB : Cb ≤ B) (h : w * (P.ε₀ + g) ≤ 256 + K) (hu : 1 ≤ w) (hq : Large Q w)
    (b : Fin 3 → ℝ) : FH.F4.bE P Cb C₀ g b Q ≤
      dens (main P B b) (FH.F8.budget X C₀ K) (X.σ/2) w * Q.vol := by
  have p : 0 < w := by linarith
  have v := volume_nn Q
  have hs : 0 ≤ (X.σ/2) := (half_pos hX.x.g11.1).le
  have c := FH.F8.budget_pos hC hK X
  have hm := pay (b:=b) p hC.le hB h
  have le : C₀*(256+K) + 2*C₀ ≤ FH.F8.budget X C₀ K := by
    unfold FH.F8.budget
    linarith [abs_nonneg X.X.C₂]
  have f : C₀*(256+K)/w + C₀*(2/w) ≤ FH.F8.budget X C₀ K * (w^(X.σ/2)/w) := by
    calc
      _ = (C₀*(256+K) + 2*C₀)/w := by ring
      _ ≤ FH.F8.budget X C₀ K/w := div_le_div_of_nonneg_right le p.le
      _ ≤ FH.F8.budget X C₀ K * (w^(X.σ/2)/w) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right c.le (Real.one_le_rpow hu hs)) p.le
  unfold FH.F4.bE dens main
  rw [show FH.n3 b = FHG.n3 b from rfl]
  linarith only [mul_le_mul_of_nonneg_right hm v,mul_le_mul_of_nonneg_left (lateral p hq) hC.le,
    mul_le_mul_of_nonneg_right f v]

theorem leaf_half (h : Setup rk X Cs ps c Cb C₀ K w) (hs : s < 3/2*c.Df)
    (hl : s ≤ w) (hu : 1 ≤ s) (hq : Large Q s) (hb : n3 b ≤ 1)
    (hB : Cb ≤ B) (G : Graph) :
    Bound rk c G (fixed c.P G b) Q s
      (dens (main c.P B b) (FH.F8.budget X C₀ K) (X.σ/2) s * Q.vol) := by
  intro hg Fl hf lam E hw _
  have hn := small_flags hf h.paper.hk (zero_le_one.trans hu) (hs.trans (bare_limit h.prior))
  subst Fl
  have hε : s*c.P.ε₀ ≤ 256 := by
    obtain ⟨_,_,_,he,_,hd⟩ := h.prior.par
    linarith only [hd,mul_le_mul_of_nonneg_right hs.le he]
  have ht : s*(c.P.ε₀+c.g) ≤ 256+K := by
    rw [mul_add]
    exact add_le_add hε ((mul_le_mul_of_nonneg_right hl (g_nonneg c)).trans h.pins)
  exact (h.bare G b hb Q (hu.trans hq.2.2) lam E hw hg.edge).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (bare_half h.c0 h.k1 h.ok hB ht hu hq b)))


theorem exact_leaf {P : Params} {u : ℝ} {Q : Box} (hu : 1 ≤ u) (v : Q.vol = u^3)
    (h : X.Ok) (ps : P.σ = X.σ)
    (l : X.X.C₁ ≤ B) (b : Fin 3 → ℝ) :
    1 + (P.p * Q.vol + X.X.C₁ * FHG.n3 b ^ 2 * Q.vol + X.X.C₂ * u ^ (2 + P.σ)) ≤
      dens (main P B b) ((1+X.X.C₂)) X.σ u * Q.vol := by
  have p : 0 < u := by linarith
  have s : 0 < X.σ := h.x.g11.1
  have v1 : 1 ≤ u^(2+X.σ) := Real.one_le_rpow hu (by linarith)
  have a : X.X.C₂ + 1 ≤ (1+X.X.C₂) := by
    linarith
  have r : (1+X.X.C₂) * (u^X.σ/u) * Q.vol = (1+X.X.C₂) * u^(2+X.σ) := by
    rw [v,Real.rpow_add p, Real.rpow_two]; field_simp
  rw [ps]
  unfold dens main
  rw [add_mul,r,add_mul]
  linarith only [v1, mul_le_mul_of_nonneg_right a (show 0 ≤ u^(2+X.σ) by positivity),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (sq_nonneg (FHG.n3 b))) (volume_nn Q)]


theorem twin_leaves (h : Setup rk X Cs ps c Cb C₀ K w) (hb : n3 b ≤ 1)
    (hB : Cb ≤ B) (hx : X.X.C₁ ≤ B) (hj : (mesh j:ℝ) ≤ w)
    (ht : FHG.B10 X.X.P₀ w c.H b) (G : Graph) :
    Twin rk c G (fixed c.P G b) j (main c.P B b) (1+X.X.C₂) (FH.F8.budget X C₀ K) X.σ := by
  intro i hi V v eq
  have x := mesh_one i
  have x0 : 0 < (mesh i:ℝ) := by linarith
  have ij : (mesh i:ℝ) ≤ mesh j := by exact_mod_cast mesh_mono hi
  have hC : 0 ≤ 1+X.X.C₂ := by linarith [h.ok.x.pos.2.2.2.2.1]
  by_cases hs : (mesh i:ℝ) < 3/2*c.Df
  · refine (leaf_half h hs (ij.trans hj) x v.lg hb hB G).mono
      (mul_le_mul_of_nonneg_right ?_ (volume_nn V))
    unfold tdens dens
    linarith only [show 0 ≤ (1+X.X.C₂) * ((mesh i:ℝ)^X.σ / (mesh i:ℝ)) by positivity]
  have a : (mesh 0:ℝ) < 3/2*c.Df := by norm_num [mesh,b₀]; linarith [h.df]
  have ni : i ≠ 0 := by rintro rfl;exact hs a
  obtain ⟨sq,l1,l2,len⟩ := eq.resolve_left ni
  have vol : V.vol = (mesh i:ℝ)^3 := by unfold Box.vol;rw [l1,l2,len];ring
  refine (h.prior_leaf sq v.side (le_of_not_gt hs) (ij.trans hj) ht G).mono
    ((exact_leaf (P:=c.P) x vol h.ok h.same.2.2.1 hx b).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_) (volume_nn V)))
  have := FH.F8.budget_pos h.c0 h.k1 X
  unfold dens
  positivity


#print axioms twin_leaves
end FH.RiskF
end

/-
Rectangular marked pressure with the exact quadratic coefficient and the surface constant independent of the window. The threshold may depend on the window.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}

def mainFee (σ : ℝ) := 2 * plainC σ 1 0 + 1

theorem fee_pos {σ : ℝ} (h : 0 < σ) : 0 < mainFee σ := by
  unfold mainFee
  linarith [plainC_nn h zero_le_one le_rfl]

def minor (X : FHG.Fix3) (C₀ K : ℝ) :=
  plainC (X.σ/2) (FH.F8.budget X C₀ K) (toll X.X.P₀)

theorem minor_nn (hX : X.Ok) (h₀ : 0 < C₀) (hK : 1 ≤ K) :
    0 ≤ minor X C₀ K :=
  plainC_nn (half_pos hX.x.g11.1) (FH.F8.budget_pos h₀ hK X).le (toll_nn _)

def dem (X : FHG.Fix3) (P : Params) (Cb : ℝ) (b : Fin 3 → ℝ) (w : ℝ) :=
  P.p + max X.X.C₁ Cb * n3 b ^ 2 + mainFee X.σ * (1 + X.X.C₂) * (w^X.σ / w)

theorem sheet_cash (h : Setup rk X Cs ps c Cb C₀ K w)
    (lim : 2 * minor X C₀ K * w^(X.σ/2) ≤ w^X.σ)
    (hw : (mesh 0:ℝ) ≤ w) (hs : w ≤ s) (hq : Large Q w) (ht : FHG.B10 X.X.P₀ w c.H b)
    (G : Graph) :
    Bound rk c G (fixed c.P G b) Q s (dem X c.P Cb b w * Q.vol) := by
  have hσ : 0 < X.σ := h.ok.x.g11.1
  have hC : 0 ≤ 1 + X.X.C₂ := by linarith [h.ok.x.pos.2.2.2.2.1]
  obtain ⟨j,_,lo,_,hi⟩ := select_mesh (j₀:=0) (w:=4*w) (fun _ => True)
    (by linarith) trivial
  have hj : (mesh j:ℝ) ≤ w := by linarith
  have lj : w ≤ 2 * (mesh j:ℝ) := by linarith [hi.resolve_right (by simp)]
  have hq' : Large Q (mesh j) := ⟨hj.trans hq.1,hj.trans hq.2.1,hj.trans hq.2.2⟩
  have hb : n3 b ≤ 1 := tilt_unit h.ok ((mesh_one 0).trans hw) ht
  have k := (twin_leaves h hb (le_max_right _ _) (le_max_left _ _) hj ht G).dyadic
    h.paper (fixed_add _ _ _) (fixed_meas _ _ _) hσ hC
    (FH.F8.budget_pos h.c0 h.k1 X).le hq' (hj.trans hs)
  rw [h.toll_eq] at k
  refine k.mono (mul_le_mul_of_nonneg_right ?_ (volume_nn Q))
  have p := zero_lt_one.trans_le (mesh_one j)
  have pw := p.trans_le hj
  have z₁ := mul_le_mul_of_nonneg_left (twice p hj lj hσ.le) (plainC_nn hσ hC le_rfl)
  have z₂ := mul_le_mul_of_nonneg_left (twice p hj lj (half_pos hσ).le)
    (minor_nn h.ok h.c0 h.k1)
  have z₃ := div_le_div_of_nonneg_right lim pw.le
  have z₄ := mul_nonneg (show 0 ≤ X.X.C₂ by linarith [h.ok.x.pos.2.2.2.2.1])
    (show 0 ≤ w^X.σ / w by positivity)
  rw [mul_div_assoc] at z₃
  have eq : plainC X.σ (1 + X.X.C₂) 0 = plainC X.σ 1 0 * (1 + X.X.C₂) := by
    unfold plainC remC; ring
  change tdens _ _ (minor X C₀ K) _ _ ≤ _
  unfold tdens dens dem main mainFee
  rw [eq] at z₁ ⊢
  rw [show FHG.n3 b = n3 b from rfl]
  linarith only [z₁,z₂,z₃,z₄]

theorem sheet_limit (h : X.Ok) (C₀ K : ℝ) :
    ∀ᶠ w : ℝ in atTop, (mesh 0:ℝ) ≤ w ∧ 2*minor X C₀ K * w^(X.σ/2) ≤ w^X.σ := by
  have hσ : 0 < X.σ := h.x.g11.1
  filter_upwards [eventually_ge_atTop (mesh 0:ℝ),
    FHGR.small_pow (by linarith : X.σ/2 < X.σ) (2*minor X C₀ K) one_pos] with w h₁ h₂
  exact ⟨h₁, by simpa using h₂⟩

#print axioms sheet_cash
#print axioms sheet_limit
end FH.RiskF
end

/-
Discarded flags on a rectangular subdivision with no assumption on aspect ratio. Cost proportional to area for a bounded number of boxes.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {ι : Type} {I : Finset ι} {V : ι → Box} {S : Set ℝ}
variable {P : Params} {r₀ : ℝ}

def Limits (Q : Box) (D : ℝ) :=
  (Q.L1:ℝ) ≤ 2*D ∧ (Q.L2:ℝ) ≤ 2*D ∧ Q.len ≤ 2*D

section
variable {F : Flag} {R : ℝ}
private theorem side {a b z x y r : ℝ} (hz : a ≤ z) (hz' : z ≤ b) (hb : b-a ≤ 2*u)
    (hx : |z-x| ≤ 1) (hy : |y-x| ≤ 16*r) (hr : 1 ≤ r) (hru : r ≤ u) :
    y ∈ spanI a (20*u) := by
  rw [abs_le] at hx hy
  simp only [spanI,Set.mem_setOf_eq,abs_le]
  exact ⟨by linarith,by linarith⟩

private theorem around {a b z x y w r : ℝ} (hz : a ≤ z) (hz' : z ≤ b)
    (hx : |z-x| ≤ 1) (hy : |y-x| ≤ 16*r) (hw : |w-x| ≤ 16*r) (hr : 1 ≤ r) (hru : r ≤ 2*R) :
    (w < a → y ∈ spanI a (64*R)) ∧ (b < w → y ∈ spanI b (64*R)) := by
  rw [abs_le] at hx hy hw
  simp only [spanI,Set.mem_setOf_eq,abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem slab_box (hb : Limits Q u) (hr : 1 ≤ F.r) (hru : F.r ≤ u) (hrR : F.r ≤ 2*R)
    {z : V3} (hz : z ∈ Q.set) (hz' : z ∈ Q3 F.x 1)
    (hn : ¬Q.deep F.x (16*F.r)) :
    Q3 F.x (16*F.r) ⊆ ⋃ f, slab Q u R f := by
  intro y hy
  obtain ⟨w,hw,hn⟩ := Set.not_subset.mp hn
  obtain ⟨a,b,d₁,d₂,t,t'⟩ := hz
  have i : x1 Q - x0 Q ≤ 2*u := by unfold x1 x0;linarith [hb.1]
  have j : y1 Q - y0 Q ≤ 2*u := by unfold y1 y0;linarith [hb.2.1]
  have k : Q.t1 - Q.t0 ≤ 2*u := by unfold Box.t1;linarith [hb.2.2]
  have sx := side a b i hz'.1 hy.1 hr hru
  have sy := side d₁ d₂ j hz'.2.1 hy.2.1 hr hru
  have st := side t t' k hz'.2.2 hy.2.2 hr hru
  have ex := around a b hz'.1 hy.1 hw.1 hr hrR
  have ey := around d₁ d₂ hz'.2.1 hy.2.1 hw.2.1 hr hrR
  have et := around t t' hz'.2.2 hy.2.2 hw.2.2 hr hrR
  by_cases h1 : w.1 < x0 Q
  · exact Set.mem_iUnion.mpr ⟨.x1lo,ex.1 h1,sy,st⟩
  by_cases h2 : x1 Q < w.1
  · exact Set.mem_iUnion.mpr ⟨.x1hi,ex.2 h2,sy,st⟩
  by_cases h3 : w.2.1 < y0 Q
  · exact Set.mem_iUnion.mpr ⟨.x2lo,sx,ey.1 h3,st⟩
  by_cases h4 : y1 Q < w.2.1
  · exact Set.mem_iUnion.mpr ⟨.x2hi,sx,ey.2 h4,st⟩
  by_cases h5 : w.2.2 < Q.t0
  · exact Set.mem_iUnion.mpr ⟨.tlo,sx,sy,et.1 h5⟩
  by_cases h6 : Q.t1 < w.2.2
  · exact Set.mem_iUnion.mpr ⟨.thi,sx,sy,et.2 h6⟩
  exact (hn ⟨le_of_not_gt h1,le_of_not_gt h2,le_of_not_gt h3,le_of_not_gt h4,
    le_of_not_gt h5,le_of_not_gt h6⟩).elim


end

def seamBase (D : ℝ) := 27 * 1228800 * D^2

theorem zones27 (h : Dv I V Q S) (n : I.card ≤ 27) (hk : 1 ≤ P.K)
    (hD : 1 ≤ D) (hB : ∀ i ∈ I, Limits (V i) D) (hf : FlagsOk P r₀ D Q Fl) (hr : 1 ≤ r₀) :
    Zones (lost P D I V Fl) (seamBase D) := by
  classical
  intro T hT
  have k1 : 1 ≤ (P.K:ℝ) := by exact_mod_cast hk
  refine ⟨⋃ i ∈ I, ⋃ f, slab (V i) D T f,?_,?_⟩
  · refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => vol_slabs (V i) (zero_le_one.trans hD)
      (zero_le_one.trans hT))).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : (I.card:ℝ) ≤ 27 := by exact_mod_cast n
    unfold seamBase
    linarith only [mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 1228800*T*D^2)]
  intro F hF ht
  obtain ⟨m,hn⟩ := List.mem_filter.mp hF
  have nr := hr.trans (hf.scale F m).1
  obtain ⟨i,hi,z,hz,hz'⟩ := touches h nr (hf.inside F m)
  have l := (hf.scale F m).2
  have nu := l.trans (div_le_self (zero_le_one.trans hD) k1)
  have hno : ¬(V i).deep F.x (16*F.r) := fun h =>
    of_decide_eq_true hn ⟨i,hi,l,h⟩
  exact (slab_box (hB i hi) nr nu ht hz hz' hno).trans
    (Set.subset_iUnion₂ (s:=fun i _ => ⋃ f, slab (V i) D T f) i hi)

theorem retain27 (h : Dv I V Q S) (n : I.card ≤ 27) (hk : 1 ≤ P.K)
    (hD : 1 ≤ D) (hB : ∀ i ∈ I, Limits (V i) D) (hf : FlagsOk P r₀ D Q Fl) (hr : 256 ≤ r₀)
    (hδ : 0 ≤ P.δ) :
    Retain I V Fl (saved P D V Fl) (4 * seamBase D) := by
  have hl := lost_ok hf I V D
  have hc : D ^ (-P.δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD (neg_nonpos.mpr hδ)
  have e : Packed (lost P D I V Fl) (seamBase D) :=
    ⟨hl.disj,fun F hF => by linarith [(hl.coef F hF).2],zones27 h n hk hD hB hf (by linarith)⟩
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (D / P.K) (by norm_num : (1:ℝ) < 4)
  have hb : ∀ F ∈ lost P D I V Fl, F.r ≤ 4^j * (1:ℝ)^2 := fun F hF =>
    by simpa using ((hl.scale F hF).2.trans hj.le)
  have t := e.bound (by unfold seamBase; positivity) j le_rfl
    (fun F hF => by simpa using (show 1 ≤ F.r by linarith [(hl.scale F hF).1])) hb
  rw [div_one] at t
  have k := retain h P D (fun F hF => hr.trans (hf.scale F hF).1)
  exact ⟨k.large,k.sub,k.pay.trans (add_le_add_right t _)⟩

#print axioms retain27
end FH.RiskF
end

/-
Split each axis at the two faces of the exact interior box. These are arbitrary integer cuts in space and arbitrary real cuts in time.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}

abbrev Tri := Fin 3
abbrev inds : Finset Tri := Finset.univ
abbrev Points := Tri × Tri × Tri
abbrev grid : Finset Points := inds ×ˢ (inds ×ˢ inds)
def center : Points := (1,1,1)
theorem center_mem : center ∈ grid := by simp [grid,inds]
theorem grid_count : grid.card ≤ 27 := by simp [grid,inds,Tri]

theorem trisectZ {x y : ℤ} {L M : ℕ} (hw : 1 ≤ w) (hg : w ≤ (y:ℝ)-x)
    (hi : w ≤ (M:ℝ)) (hu : w ≤ (x:ℝ)+L-(y+M)) :
    ∃ (o : Tri → ℤ) (l : Tri → ℕ), AxZ inds o l x L ∧
      o 1 = y ∧ l 1 = M ∧ ∀ i, w ≤ (l i:ℝ) ∧ l i ≤ L := by
  have a : x ≤ y := by exact_mod_cast (by linarith : (x:ℝ) ≤ y)
  have b : y + M ≤ x + L := by exact_mod_cast (by linarith : (y:ℝ) + M ≤ x + L)
  let o : Tri → ℤ := ![x,y,y+M]
  let l : Tri → ℕ := ![(y-x).toNat,M,(x+L-(y+M)).toNat]
  refine ⟨o,l,⟨?_,?_,?_,?_⟩,rfl,rfl,?_⟩
  · intro i _
    fin_cases i <;> simp [o,l] <;> omega
  · intro z h₁ h₂
    by_cases h : z < y
    · exact ⟨0,Finset.mem_univ _,h₁,by simp [o,l]; omega⟩
    by_cases t : z < y+M
    · exact ⟨1,Finset.mem_univ _,le_of_not_gt h,t⟩
    exact ⟨2,Finset.mem_univ _,le_of_not_gt t,by simp [o,l]; omega⟩
  · intro i _ j _ z
    fin_cases i <;> fin_cases j <;> simp [o,l] <;> omega
  · simp [inds,l,Fin.sum_univ_succ]; omega
  · intro i
    constructor
    · have cv (z : ℤ) (h : 0 ≤ z) : (z.toNat:ℝ) = z := by
        exact_mod_cast Int.toNat_of_nonneg h
      fin_cases i <;> simp [l,cv (y-x) (by omega),cv (x+L-(y+M)) (by omega)] <;> linarith
    · fin_cases i <;> simp [l] <;> omega

theorem trisectR {x y L M : ℝ} (hw : 1 ≤ w) (hg : w ≤ y-x)
    (hi : w ≤ M) (hu : w ≤ x+L-(y+M)) :
    ∃ (o l : Tri → ℝ) (S : Set ℝ), AxR inds o l x L S ∧
      o 1 = y ∧ l 1 = M ∧ ∀ i, w ≤ l i ∧ l i ≤ L := by
  let o : Tri → ℝ := ![x,y,y+M]
  let l : Tri → ℝ := ![y-x,M,x+L-(y+M)]
  refine ⟨o,l,{y,y+M},⟨?_,?_,?_,?_,by simp,?_⟩,rfl,rfl,?_⟩
  · intro i _
    fin_cases i <;> constructor <;> simp [o,l] <;> linarith
  · intro z h₁ h₂ hz
    simp at hz
    by_cases h : z < y
    · exact ⟨0,Finset.mem_univ _,h₁,by simp [o,l]; linarith⟩
    by_cases t : z < y+M
    · exact ⟨1,Finset.mem_univ _,lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hz.1),t⟩
    exact ⟨2,Finset.mem_univ _,lt_of_le_of_ne (le_of_not_gt t) (Ne.symm hz.2),
      by simp [o,l]; linarith⟩
  · intro i _ j _ z
    fin_cases i <;> fin_cases j <;> simp [o,l] <;> intros <;> linarith
  · simp [inds,l,Fin.sum_univ_succ]; ring
  · intro i _
    fin_cases i <;> simp [l] <;> linarith
  · intro i
    fin_cases i <;> simp [l] <;> constructor <;> linarith

#print axioms trisectZ
#print axioms trisectR
end FH.RiskF
end
