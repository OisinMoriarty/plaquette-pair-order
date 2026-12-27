/-
FH.W15_Model. The operator side of the exact jet identity for the ACTUAL model.
`zex_site`: the exact jet of `V84Z.model` is that of the source in rescaled time and in the site basis (`siteSrc`).
`site_dens`: the sampled densities are diagonal there, with entries `W16.nuW`.
`zex_pathW`: CONDITIONAL on the letter fields (`Letters`: the two expansions in the letters and the bounds),
`zex (model …) = W16.pathW …`, also without any probe coordinate (T and E empty). No axioms, no `sorry`.
-/
import FH.W15_Move
import FH.W16_Meet
import FH.W14_Chan
import FH.C86F_Torus
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory FH.HI FH.HR FH.HX FH.P FH.PA
noncomputable section
namespace FH.W15
open Classical FH.V84Z FH.C FH.C86Z FH.W13 FH.W14 FH.W16 FH.W14.Chan

/-! ## no probe coordinate -/
section empty
variable {n : Type} [Fintype n] [DecidableEq n] {T X E : Type} [Fintype T] [Fintype X] [Fintype E] {ι : Type} [Countable ι]
theorem wordF_vac (β : ℝ) (a : n → ℝ) (M : ι → Matrix n n ℂ) (w0 : ι → ℂ) (c : ℝ → ι → E → ℂ) (N : X → n → ℝ) (r : T → ℝ) {m : ℕ} (l : Fin m → ι) (u : Fin m → ℝ)
    (γ : Fin (m+1) → n) : wordF β a M w0 c N r l u γ Slot.vacant = wmat β a M l u γ * ∏ j, w0 (l j) := by
  show Jet.zeroProbe (Jet.base (wmat β a M l u γ) * ((∏ j, eventJ (w0 (l j)) (c (u j) (l j)) 0) * FH.C86Z.weight (exposure fun t x => (N x (γ (FH.W16.cnt u (r t))) : ℂ)) 0)) = _
  have k : ∀ j, Jet.zeroProbe (eventJ (w0 (l j)) (c (u j) (l j)) 0 : Jet (Coord T X E)) = w0 (l j) := fun j => FH.C86Z.zero_event _ _
  rw [map_mul, map_mul, Jet.zeroProbe_base, map_prod, zero_weight, Finset.prod_congr rfl fun j _ => k j]
  simp

/-- **the exact jet is the word expansion**, for any probe coordinates -/
theorem zex_word' [Nonempty X] {Z : Src n T X E} {a : n → ℝ} {M : ι → Matrix n n ℂ} {w0 : ι → ℂ} {c : ℝ → ι → E → ℂ} {N : X → n → ℝ} {C : ι → ℝ}
    (h : WD Z a M w0 c N C) (hZ : Z.Ok) : zex Z = wordJ Z.β a M w0 c N Z.s := by
  by_cases hc : Nonempty (Coord T X E)
  · exact zex_word h hZ
  · have hE : IsEmpty (Coord T X E) := not_nonempty_iff.1 hc
    let Z' : Src n Unit X E := ⟨Z.β, Z.Y, Z.N, fun _ => 0, Z.O⟩
    have ok : Z'.Ok := ⟨hZ.pos, hZ.herm, fun _ => ⟨le_rfl, hZ.pos.le⟩, hZ.slope⟩
    have w : WD Z' a M w0 c N C := ⟨h.dn, h.ym, h.om, h.cm, h.wb, h.cb, h.sm⟩
    haveI : Nonempty (Coord Unit X E) := ⟨.inl ((), Classical.arbitrary X)⟩
    have e := congrFun (zex_word w ok) Slot.vacant
    funext s
    have hs : s = Slot.vacant := funext fun i => by
      cases hi : s i with
      | none => rfl
      | some k => exact hE.elim k
    have e1 : zex Z Slot.vacant = zex Z' Slot.vacant := (zex_zero hZ).trans (zex_zero ok).symm
    rw [hs, e1, e]
    unfold wordJ
    simp only [wordF_vac]
    rfl
end empty

/-! ## the site basis -/
variable {D : Local} (b : SBas D) (d : ℕ) [NeZero d]
theorem opS_eq (A : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) : opS d A = A.submatrix (occ d).symm (occ d).symm := rfl

theorem sH_mul (A B : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) : sit b (FHG.tor d) (opS d (A * B)) = sit b (FHG.tor d) (opS d A) * sit b (FHG.tor d) (opS d B) := by
  rw [← FH.PC.sit_mul, opS_eq, opS_eq, opS_eq, submatrix_mul_equiv]
theorem sH_one : sit b (FHG.tor d) (opS d (1 : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ)) = 1 := by
  rw [opS_eq, submatrix_one_equiv]; exact FH.PC.sit_one _ _
theorem sH_add (A B : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) : sit b (FHG.tor d) (opS d (A + B)) = sit b (FHG.tor d) (opS d A) + sit b (FHG.tor d) (opS d B) := by
  rw [← FH.PC.sit_add']; rfl
theorem sH_smul (c : ℂ) (A : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) : sit b (FHG.tor d) (opS d (c • A)) = c • sit b (FHG.tor d) (opS d A) := by
  rw [opS_smul, FH.PC.sit_smul']
/-- operators of the model in the site basis -/
def siteH : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ →ₐ[ℂ] Matrix ((FHG.tor d).V → b.Λ) ((FHG.tor d).V → b.Λ) ℂ :=
  AlgHom.ofLinearMap { toFun := fun A => sit b (FHG.tor d) (opS d A), map_add' := sH_add b d, map_smul' := sH_smul b d } (sH_one b d) (sH_mul b d)
theorem siteH_apply (A) : siteH b d A = sit b (FHG.tor d) (opS d A) := rfl

theorem siteH_tr : Tr (siteH b d) := by
  refine ⟨fun A => ?_, fun A => ?_⟩
  · rw [siteH_apply, siteH_apply, ← FH.PC.sit_star]; rfl
  · rw [siteH_apply]
    unfold sit
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Um2, Matrix.one_mul, opS_eq]
    exact (occ d).symm.sum_comp fun p => A p p

theorem site_dens (y : Pl d) : siteH b d (nn2 d ((vP d).symm y)) = diagonal fun κ : (FHG.tor d).V → b.Λ => (nuW b d y κ : ℂ) := by
  have e : opS d (nn2 d ((vP d).symm y)) = two ((nF ((vP d).symm y)).submatrix (FH.C86F.onSites d) (FH.C86F.onSites d)) := by
    ext p q
    have h1 : ∀ u v : (FHG.tor d).V → Loc, (1 : Matrix (Fock d) (Fock d) ℂ) (FH.C86F.onSites d u) (FH.C86F.onSites d v) = (1 : Matrix _ _ ℂ) u v := fun u v => by
      rw [Matrix.one_apply, Matrix.one_apply]; exact if_congr (FH.C86F.onSites d).injective.eq_iff rfl rfl
    show nF ((vP d).symm y) (FH.C86F.onSites d p.1) (FH.C86F.onSites d q.1) * (1 : Matrix (Fock d) (Fock d) ℂ) (FH.C86F.onSites d p.2) (FH.C86F.onSites d q.2) +
      (1 : Matrix (Fock d) (Fock d) ℂ) (FH.C86F.onSites d p.1) (FH.C86F.onSites d q.1) * nF ((vP d).symm y) (FH.C86F.onSites d p.2) (FH.C86F.onSites d q.2) = _
    rw [h1, h1]; rfl
  rw [siteH_apply, e, FH.C86F.nF_basis]
  congr 1; funext κ
  have : vE d ((vP d).symm y) = y := (vP d).apply_symm_apply y
  rw [this]; rfl

/-! ## the model -/
variable {ε : ℝ} {P : Params} {hor : Bool} {J : ℕ} [NeZero J] {T E : Type} [Fintype T] [Fintype E] {μ : ℝ} {u : T → ℝ}
  {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ}
/-- the model in time units D.τ and in the site basis -/
def siteSrc (ε μ : ℝ) (J : ℕ) (u : T → ℝ) (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) : Src ((FHG.tor d).V → b.Λ) T (Pl d) E where
  β := J
  Y := (D.τ : ℂ) • sit b (FHG.tor d) (opS d (two (Hmu D d ε μ)))
  N y := diagonal fun κ => (nuW b d y κ : ℂ)
  s := u
  O r e := (D.τ : ℂ) • sit b (FHG.tor d) (opS d (O (D.τ * r) e))

theorem site_mv : siteSrc b d ε μ J u O = mv (siteH b d) D.τ (model D ε μ d J u O) J u := by
  unfold siteSrc mv model
  congr 1
  funext y; exact (site_dens b d y).symm

theorem site_ok (hD : D.Good) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (hO : ∀ e i j, Measurable (fun r => O r e i j) ∧ ∃ C : ℝ, ∀ r, ‖O r e i j‖ ≤ C) :
    (siteSrc b d ε μ J u O).Ok := by
  rw [site_mv]; exact mv_ok (siteH_tr b d) (model_ok hD hu hO) hD.τpos rfl fun t => rfl

/-- **rescaled time and site basis** -/
theorem zex_site [Nonempty (Coord T (Pl d) E)] (hD : D.Good) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (hO : ∀ e i j, Measurable (fun r => O r e i j) ∧ ∃ C : ℝ, ∀ r, ‖O r e i j‖ ≤ C) :
    zex (model D ε μ d J u O) = zex (siteSrc b d ε μ J u O) := by
  rw [site_mv]; exact zex_mv (siteH_tr b d) (model_ok hD hu hO) hD.τpos rfl fun t => rfl

/-- the letter fields that remain -/
structure Letters (b : SBas D) (ε μ : ℝ) (P : Params) (hor : Bool) (d : ℕ) [NeZero d] (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) (C : Itm b ε hor d → ℝ) : Prop where
  ym : ∀ i j, HasSum (fun l => w0W b ε hor d l * matW b ε P hor d l i j)
    ((-((D.τ : ℂ) • sit b (FHG.tor d) (opS d (two (Hmu D d ε μ)))) + diagonal fun κ : (FHG.tor d).V → b.Λ => (diW b ε P hor d κ : ℂ)) i j)
  om : ∀ r e i j, HasSum (fun l => slW b ε hor d ρ τ r l e * matW b ε P hor d l i j) (((D.τ : ℂ) • sit b (FHG.tor d) (opS d (O (D.τ * r) e))) i j)
  cm : ∀ l e, Measurable fun r => slW b ε hor d ρ τ r l e
  wb : ∀ l, ‖w0W b ε hor d l‖ ≤ C l
  cb : ∀ r l e, ‖slW b ε hor d ρ τ r l e‖ ≤ C l
  sm : ∀ i j, Summable fun l => C l * ‖matW b ε P hor d l i j‖

set_option maxHeartbeats 2000000 in
theorem Letters.wd {b : SBas D} {d : ℕ} [NeZero d] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ}
    {C : Itm b ε hor d → ℝ} (h : Letters b ε μ P hor d ρ τ O C) :
    WD (n := (FHG.tor d).V → b.Λ) (siteSrc b d ε μ J u O) (diW b ε P hor d) (matW b ε P hor d) (w0W b ε hor d) (slW b ε hor d ρ τ) (nuW b d) C where
  dn _ := rfl
  ym := h.ym
  om := h.om
  cm := h.cm
  wb := h.wb
  cb := h.cb
  sm := h.sm

/-- the word expansion does not depend on the way the states are enumerated -/
theorem wordJ_inst {K X T E ι : Type} (i1 i2 : Fintype K) [Fintype X] [Fintype T] [Fintype E] (β : ℝ) (a : K → ℝ) (M : ι → Matrix K K ℂ) (w0 : ι → ℂ) (c : ℝ → ι → E → ℂ) (N : X → K → ℝ) (r : T → ℝ) :
    @wordJ K ι X T E i1 _ _ _ β a M w0 c N r = @wordJ K ι X T E i2 _ _ _ β a M w0 c N r := by
  rw [Subsingleton.elim i1 i2]

set_option maxHeartbeats 2000000 in
/-- **operator side of `Stage0`**, CONDITIONAL on `Letters` -/
theorem zex_pathW {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {C : Itm b ε hor d → ℝ} (hD : D.Good) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J)
    (hO : ∀ e i j, Measurable (fun r => O r e i j) ∧ ∃ C : ℝ, ∀ r, ‖O r e i j‖ ≤ C) (h : Letters b ε μ P hor d ρ τ O C) :
    zex (model D ε μ d J u O) = pathW b ε P hor d J ρ τ u := by
  haveI : Nonempty (Pl d) := ⟨vP d (0,0)⟩
  have w := h.wd (J := J) (u := u)
  have ok := site_ok b d (ε := ε) (μ := μ) hD hu hO
  have e := zex_word' w ok
  refine Eq.trans ?_ (e.trans (wordJ_inst _ _ _ _ _ _ _ _ _))
  by_cases hc : Nonempty (Coord T (Pl d) E)
  · exact zex_site b d hD hu hO
  · have hE : IsEmpty (Coord T (Pl d) E) := not_nonempty_iff.1 hc
    funext s
    have hs : s = Slot.vacant := funext fun i => by
      cases hi : s i with
      | none => rfl
      | some k => exact hE.elim k
    have m := model_ok (ε := ε) (μ := μ) hD hu hO
    rw [hs]
    refine (zex_zero m).trans (Eq.trans ?_ (zex_zero ok).symm)
    have g := S_gexp (siteH_tr b d) m.herm D.τ J (herm_mv (siteH_tr b d) m.herm D.τ)
    show _ = (gexp (J:ℝ) ((D.τ : ℂ) • siteH b d (two (Hmu D d ε μ)))).trace
    exact ((siteH_tr b d).tr _).symm.trans (congrArg Matrix.trace g)
#print axioms zex_word'
#print axioms zex_site
#print axioms zex_pathW
end FH.W15
