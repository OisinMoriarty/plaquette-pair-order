/-
FH.R8_QPrice. The bare estimate is used at the actual open pressure,
which need only have a one-sided comparison on the sequence being tested.
-/
import FH.R8_QSeq
import FH.F8_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8.Q
open FH FH.DR FH.T.U FH.F8
variable {P₀ : Params} {c : DConst} {S : State} {Φ : MPot}
local notation "er" => ENNReal.ofReal

lemma pressure_ok (h : StateOk P₀ c S) (p : ℝ) :
    StateOk P₀ {c with Mp := |p|} {S with P := {S.P with p := p}} := by
  have e := h.exp
  have d := h.d1
  have a := h.same
  have b := h.pot
  exact ⟨⟨a.τ, a.γ, a.σ, a.ζ, a.θ₁, a.p₁, a.h₀, a.C₀, a.B, a.K⟩,
    ⟨e.σpos, e.θpos, e.θγ, e.γhalf, e.p1pos, e.p1lt, e.ζlt, e.s1, e.s2, e.s3, e.s4,
      e.s5, e.pγ, e.d17a, e.d17b⟩,
    ⟨d.h0pos, d.C0pos, d.hspos, d.Cra1, d.Cgen6, d.h0le, d.nu, d.hh, d.hB, d.cB, d.BcP,
      d.cPb, d.Bdy, d.k0, d.gap, d.sep⟩,
    ⟨b.reads, b.norm, b.small, b.periods, b.rev, b.nopin⟩,
    h.supp, h.mu, h.nu, le_rfl, h.eps⟩

def priced (S : State) (str : ℝ) := { S.P with p := pressure S str }

theorem bare_price [FHGR.U.Item3] (P₀ : Params) (c : DConst) (hc : 0 ≤ c.cμ) :
    ∃ Cb > 0, ∃ C0 > 0, ∀ S : State, StateOk P₀ c S → ∀ Φ : MPot, Fixed S c.str c.cμ Φ →
      Bare (priced S c.str) Cb C0 := by
  have ht := P₀.hτ
  obtain ⟨Cb, hb, H⟩ := FH.F4.F8 ht
  obtain ⟨C0, h0, hb'⟩ := H c.cμ (1 + P₀.τ * c.cμ) hc (by positivity)
  refine ⟨Cb, hb, C0, h0, fun S hs Φ f => ?_⟩
  have pw : FH.F4.PTie (priced S c.str) (1 + P₀.τ * c.cμ) :=
    FH.F4.ptie_of_pres f.strip (pressure_ok hs _) f.pres ⟨Φ, f.sup⟩
  have ok : FH.F4.POk (priced S c.str) P₀.τ c.cμ (1 + P₀.τ * c.cμ) :=
    ⟨hs.same.τ, hs.eps, hs.mu, hs.nu, pw⟩
  intro g b Ψ d Q l lam w e
  have w' : FH.F4.InBox Q lam := fun a ha =>
    ⟨(w a ha).2.1, (w a ha).2.2.1.le, (w a ha).2.2.2.1.le⟩
  exact (hb' _ ok g d.zero b Q d.tilt l Ψ d.pot e lam w').1 (fun _ => 1) (fun _ => le_rfl)

/-- Uniform per-volume cost for a leaf of the graded subdivision. -/
def budget (C₀ C₂ : ℝ) := |C₂| + 258 * C₀

def coeff (P₀ : Params) (C₀ C₂ : ℝ) :=
  plainC P₀.σ (budget C₀ C₂) (FH.F8.seam P₀.τ)

variable {A : PriorPreds} {D Cb C₀ C₁ C₂ : ℝ} {b : V3_D} {i : ℕ}

lemma mesh_pos (i : ℕ) : 0 < (mesh i : ℝ) := zero_lt_one.trans_le (mesh_one i)

lemma small_mesh (hs : StateOk P₀ c S) (pri : SPrior_D A c S D)
    (a : i = 0 ∨ (mesh i : ℝ) < 3/2*S.Df) : (mesh i : ℝ) * (S.P.ε₀ + 0) ≤ 256 := by
  rw [add_zero]
  rcases a with rfl | h
  · norm_num [mesh, b₀]
    linarith [hs.pot.small]
  · linarith [mul_le_mul_of_nonneg_right h.le hs.eps, pri.e1]

lemma mesh_zo (hs : StateOk P₀ c S) (pri : SPrior_D A c S D)
    (hc : 0 < C₀) (sup : KQ.Sup S Φ) (bare : Bare (priced S c.str) Cb C₀)
    (hb : n3 b ≤ 1) (B : ℝ) (hq : Cb ≤ B)
    (sm : i = 0 ∨ (mesh i : ℝ) < 3/2*S.Df)
    (V : Box) (v : Block V (mesh i)) (lam : Record) (hl : FHG.Unrestr V lam) :
    FHG.Zo S.P 0 b Φ .open_ V lam ≤
      er (Real.exp (dens (max S.P.p (pressure S c.str) + B * n3 b ^ 2)
        (budget C₀ C₂) S.P.σ (mesh i) * V.vol)) := by
  have dg : Data (priced S c.str) 0 b Φ := ⟨le_rfl, zero_le_one, hb, sup.2⟩
  have hC : 0 ≤ budget C₀ C₂ := by unfold budget; positivity
  have t : C₀ * 256 + 2 * C₀ ≤ budget C₀ C₂ := by unfold budget; linarith [abs_nonneg C₂]
  have hr := bare.scale dg hc.le hs.exp.σpos.le hC t
    (pay (mesh_pos i) hc.le hq (small_mesh hs pri sm)) (mesh_one i) v.lg hl .open_
  change FHG.Zo (priced S c.str) 0 b Φ .open_ V lam ≤ _
  refine hr.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right ?_ (volume_nn V))))
  exact add_le_add (add_le_add (le_max_right _ _) le_rfl) le_rfl

lemma mesh_p4 (hs : StateOk P₀ c S) (pri : SPrior_D A c S D)
    (hc : 0 < C₀) (sup : KQ.Sup S Φ)
    (p4 : KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hb : n3 b ≤ DT.rad S.P (mesh i)) (B : ℝ) (hq : C₁ ≤ B)
    (sm : 3/2*S.Df ≤ (mesh i : ℝ)) (lg : (mesh i : ℝ) ≤ (1 - c.cgap) * D)
    (V : Box) (sq : V.IsCube) (l1 : V.L1 = mesh i) (e : V.s = (mesh i : ℝ))
    (lam : Record) (hl : FHG.Unrestr V lam) :
    FHG.Zo S.P 0 b Φ .open_ V lam ≤
      er (Real.exp (dens (max S.P.p (pressure S c.str) + B * n3 b ^ 2)
        (budget C₀ C₂) S.P.σ (mesh i) * V.vol)) := by
  have a := p4 S D hs trivial _ (mesh_one i) (pri.sides _ sm lg).2.1 V lam b sq e hl hb
  rw [KQ.zfree_zo sup] at a
  refine a.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hv : V.vol = (mesh i : ℝ) ^ 3 := FHGR.Q_vol sq e (by rw [l1])
  have ht : budget C₀ C₂ * ((mesh i : ℝ)^S.P.σ / (mesh i : ℝ)) * V.vol =
      budget C₀ C₂ * (mesh i : ℝ) ^ (2 + S.P.σ) := by
    have hi := mesh_pos i
    rw [hv, Real.rpow_add hi, Real.rpow_two]
    field_simp
  unfold dens
  rw [add_mul, ht, add_mul]
  have ht' : C₂ ≤ budget C₀ C₂ := by unfold budget; linarith [le_abs_self C₂]
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_right ht' (by positivity))
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (volume_nn V)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (sq_nonneg _)) (volume_nn V)

lemma rad_mesh (P : Params) (h : ExpOk P) {i j : ℕ} (hij : i ≤ j) :
    DT.rad P (mesh j) ≤ DT.rad P (mesh i) := by
  have p (i : ℕ) : 0 < mesh i := by exact_mod_cast mesh_pos i
  rw [rad_val h (p j), rad_val h (p i)]
  exact Real.rpow_le_rpow_of_nonpos (mesh_pos i) (by exact_mod_cast mesh_mono hij)
    (by unfold Params.δ; linarith [h.θpos,h.θγ,h.σpos])

theorem rect_price (hs : StateOk P₀ c S) (pri : SPrior_D A c S D)
    (hc : 0 < C₀) (sup : KQ.Sup S Φ) (bare : Bare (priced S c.str) Cb C₀)
    (p4 : KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    {j : ℕ} (hb : n3 b ≤ DT.rad S.P (mesh j)) (B : ℝ) (h1 : C₁ ≤ B) (h2 : Cb ≤ B)
    (small : (mesh j : ℝ) ≤ (1 - c.cgap) * D)
    {Q : Box} (lg : Large Q (mesh j)) :
    openSup S 16 Q b ≤
      ((dens (max S.P.p (pressure S c.str) + B * n3 b ^ 2)
        (coeff P₀ C₀ C₂) S.P.σ (mesh j) * Q.vol : ℝ) : EReal) := by
  have hunit := hb.trans (rad_le_one hs.exp (show 0 < mesh j by exact_mod_cast mesh_pos j))
  have d : Data S.P 0 b Φ := ⟨le_rfl, zero_le_one, hunit, sup.2⟩
  have hC : 0 ≤ budget C₀ C₂ := by unfold budget; positivity
  apply KQ.unr_half le_rfl
  intro lam hl
  rw [KQ.zfree_zo sup, coeff, ← hs.same.σ, ← hs.same.τ]
  refine dyadic d hs.exp.σpos hC ?_ lg hl trivial
  intro i hi V v eq
  unfold FH.HX.Cu.SS
  refine iSup₂_le fun lam' hl' => ?_
  by_cases h : i = 0 ∨ (mesh i : ℝ) < 3/2*S.Df
  · exact mesh_zo hs pri hc sup bare hunit B h2 h V v lam' hl'
  push_neg at h
  obtain ⟨sq,l1,-⟩ := eq.resolve_left h.1
  have le : (mesh i : ℝ) ≤ mesh j := by exact_mod_cast mesh_mono hi
  exact mesh_p4 hs pri hc sup p4 (hb.trans (rad_mesh _ hs.exp hi)) B h1 h.2
    (le.trans small) V sq l1 v.side lam' hl'

end FH.R8.Q
#print axioms FH.R8.Q.bare_price
#print axioms FH.R8.Q.rect_price
