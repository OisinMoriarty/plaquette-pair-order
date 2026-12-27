import FH.RF_Division
import FH.SH_PPressure
import FH.R3_F20
import FH.R8_Cst
import FH.K_Meas

/-
The empty history supplies an unconditional lower bound for every admissible uniform interior upper price.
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
variable {U : ℝ}

def still : Word := fun _ => .e
def emptyRec : Record := ⟨still,still,[]⟩

theorem stand (hp : FH.U.SPrior rk (XF X Cs ps) c)
    (hP : 0 < ps) (hdf : Cs ≤ c.Df) :
    FH.B.Stand Cs c.P ∧ -1 ≤ c.P.p := by
  obtain ⟨_,_,_,h0,_,h1⟩ := hp.par
  have h2 : Cs * c.P.ε₀ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hdf h0]
  have hν : |c.P.ν-1|^2 ≤ Cs*c.P.ε₀ := hp.std.2.1
  rw [sq_abs] at hν
  have h3 : |c.P.p - ps| ≤ Cs*c.P.ε₀ := hp.std.2.2
  obtain ⟨h4,_⟩ := abs_le.mp h3
  exact ⟨⟨h0,hp.c11.small,hp.std.1,by nlinarith,by nlinarith⟩,by linarith⟩

theorem zero_weight (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : History → ℝ)
    (Q : Box) (ts : Fin 0 → ℝ) :
    weight P g b Φ Q still still [] ts (fun i => i.elim0) =
      er (Real.exp (-(b 2) * (P.ν * Q.vol) + Φ ⟨still,[]⟩)) := by
  have occ : occupation Q still [] = 0 := by
    simp [occupation,count,wordAt,chron,run,still,Letter.n]
  simp [weight,allActs,chron,run,current,occ,Fin.sum_univ_succ,FH.er]

theorem idle (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (R : Box) :
    er (Real.exp (-(b 2) * (P.ν * R.vol) + PhiOnM Φ R .open_ [] ⟨still,[]⟩)) ≤
      Zo P g b Φ .open_ R emptyRec := by
  unfold Zo ZoF kernelF
  refine le_trans ?_ (ENNReal.le_tsum 0)
  refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → FreeEvent))
  have hs : simplex R 0 = Set.univ := by ext ts; simp [simplex,StrictMono]
  simp only [hs,Measure.restrict_univ,emptyRec,Record.timed,List.map_nil,
    zero_weight,mul_one,lintegral_const]
  simp [volume_pi]

theorem Inner.lower (h : Inner c b R U) (hp : FH.U.PotOkM c.P.ε₀ c.Φ)
    (hl : 1 ≤ R.len) (hb : n3 b ≤ 1) (hst : FH.B.Stand Cs c.P) :
    -(5 * R.vol) ≤ U := by
  have hu := h emptyRec .open_ (by simp [Unrestr,emptyRec]) trivial
  have l := (idle c.P c.g b c.Φ R).trans (FH.K.up_iff.mp hu)
  have e := Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos U).le).mp l)
  have k := (abs_le.mp (FH.U.phi_boundF hp hst.1 hl .open_ [] ⟨still,[]⟩)).1
  have hv := volume_nn R
  have wu := hst.2.2.2.2
  have w₀ := hst.2.2.2.1
  have z := mul_le_mul (((le_abs_self (b 2)).trans (abs_le_n3 b 2)).trans hb)
    wu w₀ zero_le_one
  linarith only [e,k,mul_le_mul_of_nonneg_right z hv,mul_le_mul_of_nonneg_right hst.2.1 hv]

#print axioms stand
#print axioms Inner.lower
end FH.RiskF
end

/-
Retain the saving on one full edge in B.8. The previous general upper bound in Need_B_8 drops this saving.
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
variable {L : ℝ}

theorem one_edge (hG : GraphOk Q G) (hb : n3 b ≤ 1)
    (hp : ∀ e, Full Q G e → 24 ≤ (G.edge e).charge)
    (h : ∃ e, Full Q G e ∧ L ≤ (G.edge e).charge) :
    edgeX Q 1 G (fun _ => b) - charges Q G ≤ 24 - L := by
  classical
  obtain ⟨e,he,hl⟩ := h
  have k := FH.U.edgeX_leF hG hb
  let f := fun i => (if Full Q G i then (G.edge i).charge else 0) -
    (if Full Q G i then (24:ℝ) else 0)
  have hn : ∀ i ∈ Finset.univ, 0 ≤ f i := by
    intro i _
    unfold f
    split_ifs with h
    · exact sub_nonneg.mpr (hp i h)
    · simp
  have u := Finset.single_le_sum hn (Finset.mem_univ e)
  unfold f at u
  rw [if_pos he,if_pos he,Finset.sum_sub_distrib] at u
  unfold charges aggregate
  linarith only [u,hl,k]

theorem gross (hG : GraphOk Q G) (hb : n3 b ≤ 1)
    (hp : ∀ e, Full Q G e → 24 ≤ (G.edge e).charge)
    (h : ∃ e, Full Q G e ∧ c.Λ-1 ≤ (G.edge e).charge)
    (hst : FH.B.Stand Cs c.P) (pot : FH.U.PotOkM c.P.ε₀ c.Φ) (hl : 1 ≤ Q.len)
    (rk : RankRule) (lam : Record) (E : ExtM)
    (hL : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
      weight c.P c.g b (PhiOnM c.Φ Q E G.marks) Q lam.wlo lam.whi (presG Q lam G) ts ev ≠ 0 →
      c.g ^ (FH.B.nPin ev + nSrc Q G) ≤ Real.exp (-L)) :
    upper (Zw rk c.P c.g b c.Φ E Q lam G c.H [] fun _ => 1)
      ((cV c.P Cs + 1056*c.P.τ)*Q.vol + 25 - c.Λ - L) := by
  classical
  have m := FH.U.ZG_leF hst (g_nonneg c) hb pot hl E lam G hL
    (f:=fun _ => 1) (fun _ => le_rfl)
  have l := one_edge hG hb hp h
  unfold Zw
  simp only [List.map_nil,List.sum_nil,List.prod_nil,add_zero,one_mul]
  apply FH.K.up_iff.mpr
  refine (mul_le_mul_left' m _).trans ?_
  rw [er_exp]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  unfold charges aggregate at l
  linarith only [l]

#print axioms gross
end FH.RiskF
end

/- Split into the two regimes, with a short-side estimate independent of the clearing assertion. -/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

variable {rk : RankRule} {X : Fixd}
theorem split (hX : FixOk X) {c : Case} (h : FH.U.SPrior rk X c)
    (hD : 1 ≤ c.D) :
    (c.D < 3*c.Df ∧ c.D < c.r₀) ∨
    3/2*c.Df ≤ (1-8*X.d)*c.D ∧ (1-8*X.d)*c.D ≤ (1-X.cgap)*c.D := by
  have a := mul_le_mul_of_nonneg_right hX.dd.2 (zero_le_one.trans hD)
  have b := mul_le_mul_of_nonneg_right (hX.gap.2.trans (min_le_left _ _))
    (zero_le_one.trans hD)
  rcases lt_or_ge ( (1-8*X.d)*c.D ) ( 3/2*c.Df ) with lt|ge
  · left
    obtain ⟨hd,hΛ,hr,_⟩ := h.par
    have hdf : c.Df ≤ c.Df^4 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 4 by decide)
    have h1 : c.Df ≤ c.Λ := hdf.trans hΛ
    have h2 : 3*c.Df ≤ 2*c.Λ^2+1 := by nlinarith
    exact ⟨by linarith, lt_of_lt_of_le (by linarith : c.D < 2*c.Λ^2+1)
      ((Real.add_one_le_exp _).trans hr)⟩
  · exact Or.inr ⟨ge,by linarith⟩

#print axioms split
end FH.RiskF
end

/-
Direct lower-range reduction even when D is smaller than 3Df/(2K). No B.10 or admission hypothesis is used.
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
variable {U e : ℝ}

theorem Nucleus.vol_le (p : Nucleus Q R D w) : R.vol ≤ Q.vol := by
  obtain ⟨M⟩ := p.cut
  have t := Finset.single_le_sum (f:=fun i => (M.V i).vol)
    (fun i _ => volume_nn _) center_mem
  simp only [M.dv.vol,M.mid] at t
  exact t

theorem terminal_margin (p : Nucleus Q R c.D w) (h : Setup rk X Cs ps c Cb C₀ K w)
    (hst : FH.B.Stand Cs c.P) (hP : -1 ≤ c.P.p)
    (hu : Inner c b R U) (hb : n3 b ≤ 1)
    (hlo : c.D < 3*c.Df) (hw : 81 * (2*(cV X.X.P₀ Cs + 1056*X.X.P₀.τ)+100) ≤ c.D) :
    (cV c.P Cs + 1056*c.P.τ)*Q.vol + 25 - c.Λ - 0 ≤ U + c.P.p * (Q.vol-R.vol) := by
  have hD : 1024 ≤ c.D := by linarith [p.small,p.width]
  have hp : 1 ≤ c.D := by linarith
  have hc := (cube p.parent p.side hD).2.2
  have hl := hu.lower h.prior.c11 ((show 1 ≤ w by linarith [p.width]).trans p.inner_size.2.2)
    hb hst
  have hl' := mul_le_mul_of_nonneg_right hP (sub_nonneg.mpr p.vol_le)
  have h₁ := pow_le_pow_left₀ (zero_le_one.trans hp) hlo.le 4
  have h₂ := mul_le_mul_of_nonneg_right hw (pow_nonneg (zero_le_one.trans hp) 3)
  have h₃ := one_le_pow₀ hp (n:=3)
  have ht := X.X.P₀.hτ
  have h₄ := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ cV X.X.P₀ Cs + 1056*X.X.P₀.τ by unfold cV; positivity)
  have hτ : cV c.P Cs = cV X.X.P₀ Cs := by unfold cV; rw [h.same.1]
  rw [hτ,h.same.1]
  linarith only [h₁,h₂,h₃,h₄,h.prior.par.2.1,hl,hl',p.vol_le,hc]

theorem short_bound (p : Nucleus Q R c.D (X.X.d*c.D))
    (h : Setup rk X Cs ps c Cb C₀ K (X.X.d*c.D))
    (hcs : 0 < Cs) (hps : 0 < ps) (hc : Cs ≤ c.Df)
    (lim : 2 * minor X C₀ K * (X.X.d*c.D)^(X.σ/2) ≤ (X.X.d*c.D)^X.σ)
    (hu : (mesh 0:ℝ) ≤ X.X.d*c.D) (ht : FHG.B10 X.X.P₀ c.D c.H b)
    (hg : Safe c G (fixed c.P G b) Q c.D) (hf : FlagsOk c.P c.r₀ c.D Q Fl)
    (hl : Unrestr Q lam) (he : FH.U.ExtOk E Q lam)
    (hU : Inner c b R U)
    (hlo : (1-8*X.X.d)*c.D < 3/2*c.Df)
    (hw : 81 * (2*(cV X.X.P₀ Cs + 1056*X.X.P₀.τ)+100) ≤ c.D) :
    upper (Zw rk c.P c.g b c.Φ E Q lam G c.H Fl fun _ => 1)
      (bill X c.P b c.D Q R Cb 0 U + unitFee X.X.P₀.τ * c.D^2) := by
  have hD : 1 ≤ c.D := by linarith [p.width,p.small]
  obtain ⟨hs,hr⟩ := (split (XF_ok h.ok hcs hps)
      h.prior hD).resolve_right (fun k => hlo.not_ge k.1)
  have hn := small_flags hf h.paper.hk (zero_le_one.trans hD) hr
  subst Fl
  by_cases hex : ∃ e, Full Q G e
  swap
  · exact paid_frame p h lim hu ht hg hf hl he
      (bare_quiet (p.margin.weak (by linarith [p.width])) hg.graph hex) hU
  obtain ⟨i,hi⟩ := hex
  have hb : n3 b ≤ 1 := tilt_unit h.ok hD ht
  have hw' : 1 ≤ Q.len := by rw [p.parent.2.2.2,p.side];exact hD
  have hδ := Real.rpow_le_one_of_one_le_of_nonpos hD (neg_nonpos.mpr h.paper.hδ)
  obtain ⟨hst,hP⟩ := stand h.prior hps hc
  have m := gross hg.graph.toGraphOk hb (fun i _ => h.charge hD hg.price i)
    ⟨i,hi,(sub_le_sub_left hδ _).trans (hg.price i)⟩ hst h.prior.c11 hw' rk lam E (L:=0)
    (fun _ _ _ _ => by rw [neg_zero,Real.exp_zero]; exact pow_le_one₀ (g_nonneg c) (g_le c))
  refine m.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hz : 0 ≤ unitFee X.X.P₀.τ * c.D^2 := by
    have := X.X.P₀.hτ; unfold unitFee; positivity
  exact (terminal_margin p h hst hP hU hb hs hw).trans
    ((base_cost h.ok (zero_le_one.trans hD) le_rfl).trans (le_add_of_nonneg_right hz))

#print axioms short_bound
end FH.RiskF
end

/-
Exact reduction to large-side clearing. The pressure, width, seam, bare and small-range steps are closed without this remaining comparison.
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

open Classical in
def Hit (rk : RankRule) (c : Case) (W : Wit) (r : RCand) :=
  er (3 / 4) ≤ W.EE rk c r (fun h P => if Admitted c.P c.H P (candRec rk h P) then 1 else 0)

def Cap (rk : RankRule) (c : Case) (W : Wit) (R : Box) (t : ℝ) :=
  ∀ G : Graph, FH.U.GraphOk W.Q G → (∀ i, c.Λ - c.D ^ (-c.P.δ) ≤ (G.edge i).charge) →
    ∀ Fl, FlagsOk c.P c.r₀ c.D W.Q Fl → Quiet R G Fl →
    ∀ lam E, Unrestr W.Q lam → FH.U.ExtOk E W.Q lam →
      upper (Zw rk c.P c.g W.b c.Φ E W.Q lam G c.H Fl fun _ => 1) t

def Long (rk : RankRule) (X : FHG.Fix3) (Cs ps : ℝ) :=
  ∃ C ≥ 0, ∃ Df₀ : ℝ, ∀ c : Case, FH.U.SPriorv rk (XF X Cs ps) Df₀ c →
  Range c → B9 c.P c.D c.H c.Hact → 3/2*c.Df ≤ (1-8*X.X.d)*c.D →
  ∀ W : Wit, FH.U.WitOk rk W c 1 → W.adm = false → (∀ fl, W.ev fl = 1) →
  B10 c.P c.D c.H W.b → ∀ r : RCand, r.u = (1 - 8 * X.X.d)*c.D →
  r.Ok c.P c.D X.X.d X.X.d W.Q → Hit rk c W r →
  ∀ R : Box, Nucleus W.Q R c.D (X.X.d*c.D) →
    ∀ t, Cap rk c W R t → upper (W.mass rk c fun _ => 1) (t + C*c.D^2)

theorem cap_of (h : Setup rk X Cs ps c Cb C₀ K (X.X.d*c.D))
    (lim : 2 * minor X C₀ K * (X.X.d*c.D)^(X.σ/2) ≤ (X.X.d*c.D)^X.σ)
    (hu : (mesh 0:ℝ) ≤ X.X.d*c.D) {W : Wit} (ht : FHG.B10 X.X.P₀ c.D c.H W.b)
    (p : Nucleus W.Q R c.D (X.X.d*c.D)) {U : ℝ} (hU : Inner c W.b R U) :
    Cap rk c W R (bill X c.P W.b c.D W.Q R Cb 0 U + unitFee X.X.P₀.τ*c.D^2) := by
  intro G hg hc Fl hf hq lam E hl he
  have hd : 1 ≤ c.D := by linarith [p.width,p.small]
  exact paid_frame p h lim hu ht (h.safe hd hg (tilt_unit h.ok hd ht) hc) hf hl he hq hU

set_option maxHeartbeats 900000 in
theorem cut_of_long (hX : X.Ok) (hcs : 0 < Cs) (hps : 0 < ps)
    (win : Window rk X Cs ps Cb C₀ K) (step : Long rk X Cs ps) :
    FH.U.R3.Core_F20_cut rk (XF X Cs ps) 64 1024 Cb (fee X.σ) := by
  intro _ hd
  obtain ⟨C,hC,Df₀,clear⟩ := step
  refine ⟨max (max 256 Cs) Df₀, ?_⟩
  intro cs W hs hr hw e he
  have hσ : 0 < X.σ := hX.x.g11.1
  have hg : Tendsto (fun n => X.X.d*(cs n).D) atTop atTop :=
    hs.old.top.const_mul_atTop hX.x.dd.1
  have hD := hs.old.top
  filter_upwards [hg.eventually_ge_atTop 1024,hg.eventually (sheet_limit hX C₀ K),
    hD.eventually_ge_atTop (81*(2*(cV X.X.P₀ Cs + 1056*X.X.P₀.τ)+100)),
    hD.eventually (FH.small_pow (by linarith : 2 < 2 + X.σ) (unitFee X.X.P₀.τ+C) he)]
    with n h1 h2 h3 h4 r ru ro rhit
  rw [Real.rpow_two] at h4
  have pri := hs.pri n
  obtain ⟨hw₁,hw₂,hw₃,hw₄⟩ := hw n
  change 64 * X.X.d ≤ 1 / 4 at hd
  have pd : 0 ≤ (cs n).D := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ X.X.d*(cs n).D)
    hX.x.dd.1
  have z := mul_le_mul_of_nonneg_right hd pd
  have df : 256 ≤ (cs n).Df ∧ Cs ≤ (cs n).Df := max_le_iff.mp
    ((max_le_iff.mp pri.df).1)
  have hl : X.X.d*(cs n).D ≤ (cs n).D := by linarith
  have hu : X.X.d*(cs n).D ≤ (1-X.X.cgap)*(cs n).D := by
    have g := mul_le_mul_of_nonneg_right (hX.x.gap.2.trans (min_le_right _ _)) pd
    linarith
  have setup := in_window hX win pri.old df.1 (hr n) (hs.old.rate n)
    ((mesh_one 0).trans h2.1) hu hl
  have tilt := field_at pri.old hw₄
  obtain ⟨R,p⟩ := place hw₁.cube.1 hw₁.cube.2 h1 (by linarith)
  refine ⟨R,p.box,p.len.trans ?_,?_⟩
  · change _ = (1-64*X.X.d)*(cs n).D
    ring
  intro U hU
  let cost := bill X (cs n).P (W n).b (cs n).D (W n).Q R Cb 0 U + unitFee X.X.P₀.τ*(cs n).D^2
  have g : upper ((W n).mass rk (cs n) fun _ => 1) (cost + C*(cs n).D^2) := by
    rcases lt_or_ge ((1-8*X.X.d)*(cs n).D) (3/2*(cs n).Df) with lt|le
    · have wall : Unrestr (W n).Q (W n).wall := by simpa [hw₂] using hw₁.wall
      have t := short_bound p setup hcs hps df.2 h2.2 h2.1 tilt
        (setup.safe (by linarith) hw₁.graph (tilt_unit hX (by linarith) tilt) hw₁.ch)
        hw₁.flags wall hw₁.ext hU lt h3
      unfold Wit.mass
      simp_rw [hw₃,one_mul]
      exact t.trans (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right (by positivity)))
    exact clear _ ⟨pri.old,pri.F,(max_le_iff.mp pri.df).2⟩ (hr n) (hs.old.rate n) le _
      hw₁ hw₂ hw₃ hw₄ r ru ro rhit R p cost (cap_of setup h2.2 h2.1 tilt p hU)
  refine g.trans (EReal.coe_le_coe_iff.mpr ?_)
  change cost + _ ≤ bill X (cs n).P (W n).b (cs n).D (W n).Q R Cb e U
  unfold cost bill
  linarith only [h4]

#print axioms cut_of_long
end FH.RiskF
end

/-
Reduce the required F.20 estimate to the large-side comparison proved in RF_All. No assumption on a microscopic response is used.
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

variable [FHGR.U.Item3] {M : FH.HI.Local} {rk₀ : FH.B.RankRule}
variable {b₀ : FH.PA.SBas M} {cst : FH.PA.CstF}

def Live (M : FH.HI.Local) (rk₀ : FH.B.RankRule) (b₀ : FH.PA.SBas M)
    (cst : FH.PA.CstF) : Prop :=
  ∃ A > 0, ∃ Af > 0, ∃ Cb ≥ 0, ∃ Cσ : ℝ → ℝ, (∀ σ, 0 < Cσ σ) ∧
    ∀ X : FHG.Fix3, FHGR.U.Adm3 X → X.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0,
    StdAt (FH.P.modelP M (FH.R6.prefB M b₀ cst)) Cs ps →
    FH.U.R3.Core_F20_cut (FH.W.rkF rk₀) (XF X Cs ps) A Af Cb (Cσ X.X.P₀.σ)

theorem live_of_long (hM : M.Good) (hm : FH.U.MeasOk (FH.W.rkF rk₀))
    (step : ∀ X : FHG.Fix3, FHGR.U.Adm3 X → X.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0,
    StdAt (FH.P.modelP M (FH.R6.prefB M b₀ cst)) Cs ps →
    64*X.X.d ≤ 1/4 → Long (FH.W.rkF rk₀) X Cs ps) :
    Live M rk₀ b₀ cst := by
  obtain ⟨Cb,hb,H⟩ := global_window hM
  refine ⟨64,by norm_num,1024,by norm_num,Cb,hb.le,fee,fee_all,?_⟩
  intro Y hy ht Cs hc ps hp st hd ha
  obtain ⟨_,_,_,_,win⟩ := H _ hm _ Y hy ht Cs hc ps hp st
  exact cut_of_long hy.ok hc hp win (step Y hy ht Cs hc ps hp st ha) hd ha

#print axioms live_of_long
end FH.RiskF
end
