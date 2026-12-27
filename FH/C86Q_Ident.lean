/-
C86Q_Ident. `D84P.Probes` for the concrete path, from H7, H8, H9 of group A of H.13 (modules W13_*, W13L_*),
the additions `Located`, `Measured`, `EffInt`, and the exact side `Exact`,
`ExactBounds`.
-/
import FH.C86Q_Probes

open MeasureTheory Filter FH.C Function
noncomputable section
namespace FH.C86Q
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open FH.C86P.Physical (Earlier Lists)
open FH.HR.D84P (Responses Identities ExactBounds SecondJet FirstJet CrossTV PairTV)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}
  (q : Couplings b ε hor d) (h₂ : 2 ≤ d)

/-- H8 of group A of H.13 (modules W13_*, W13L_*) for the normalized families -/
def AllH8 (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop :=
  ∀ {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
    Interface.Probes b ε hor d J r ρ τ 8 → Interface.H8 b ε P hor d J c R₀ r ρ τ N

/-- `EffInt` for the partitions of the cell k -/
def AllEff (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
    (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (k : ℕ) : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ) (δ : ℝ), HR.Path.Part n x δ → ∀ ch, EffInt b ε hor d q h₂ P J c R₀ N (Wins.part n x ch) k

local notation "𝐐" => path b ε P hor d J c R₀ N q h₂

theorem CrossTV.le {ι : Type} [Fintype ι] {n : ℕ} {a : ℕ → ι → ι → ℝ} {s t : ℝ} (h : CrossTV n a s) (hst : s ≤ t) : CrossTV n a t :=
  ⟨fun i => (h.row i).trans hst, fun i => (h.col i).trans hst⟩

/-- the three uses of H7 have the same shape -/
theorem second_law (hD : D.Good) (h : Earlier b ε P hor d J c R₀ A N) (hm : AllMoments b ε P hor d J c R₀ N)
    (hs : AllMeasured b ε P hor d J c R₀ N) (hloc : Located b ε hor d q h₂ P J c R₀ N) (h8 : AllH8 b ε P hor d J c R₀ N)
    (hL : FH.B86T.Large (FH.B86T.jetC c.Cv 0) (67+9+(0:ℕ)) c.ν R₀)
    {k : ℕ} (hk : k < J) (hi : AllEff b ε P hor d J c R₀ N q h₂ k) {η δ₀ M : ℝ} {X : Responses d}
    (hex : Exact b ε hor d q h₂ P J c R₀ N k η X) (hM : 1 ≤ M)
    (hδ : HR.dlt (FH.B86T.jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0 ≤ M * δ₀)
    {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (hp : HR.Path.Part n x δ) (ch : Fin 3) (w : Link d → ℝ) (e : ℕ → ℝ) (U : ℕ → HB d J → ℝ)
    (hU : ∀ m < n, ∀ γ, U m γ = rawU P J c R₀ N q h₂ k x ch w m γ)
    (he : ∀ m < n, e m = if ch = 2 then X.count w (x m) (x (m+1)) else X.signed (decide (ch = 0)) w (x m) (x (m+1))) :
    SecondJet (𝐐) M η δ₀ n w e U := by
  obtain ⟨Z, ⟨hZ,_,hmass⟩, -, hE⟩ := hex n x δ hp ch
  set z := Interface.Zeff b ε P hor d J c R₀ N with hz
  set μ := muB P J 0 (∅ : Finset (MkB d J)) with hμ
  let F := effI b ε hor d q h₂ P J c R₀ N (Wins.part n x ch) k
  let Y := Interface.effJ b ε P hor d J c R₀ (noRead J) ((Wins.part n x ch).O q h₂ k) ((Wins.part n x ch).V q h₂ k) N
  have hF : ∀ u, Integrable (fun γ => F γ u) μ := hi n x δ hp ch
  have hY (u) : Y u = ∫ γ, F γ u ∂μ := rfl
  have hη : 0 ≤ η := by
    have := (Jet.mass_nn _).trans hmass
    exact nonneg_of_mul_nonneg_left this hZ
  let r : ℕ → Link d → Link d → ℝ := fun m i j => if h : m < n then ((Z - Y) (duo (⟨m,h⟩,i) (⟨m,h⟩,j))).re / z else 0
  have hr (m : Fin n) (i j) : r m i j = ((Z - Y) (duo (m,i) (m,j))).re / z := dif_pos m.isLt
  let G : Fin n → HB d J → ℂ := fun m γ => ∑ i, ∑ j, (w i * w j : ℝ) * F γ (duo (m,i) (m,j))
  have hG (m) : Integrable (G m) μ := integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hF _).const_mul _
  have hGI (m) : ∫ γ, G m γ ∂μ = ∑ i, ∑ j, (w i * w j : ℝ) * Y (duo (m,i) (m,j)) := by
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hF _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => (hF _).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hY]
  have hpt (m : Fin n) (γ) : (G m γ).re = Real.exp (expo b ε P hor d J c R₀ N γ) * (U m γ + HR.D84P.quad w (hess P J c R₀ N q h₂ k n x ch γ m)) := by
    rw [hU m m.isLt γ]
    exact square_out q h₂ hD h.regular (C86.lists h) hm k n x ch w m γ
  let g : HB d J → ℝ := fun γ => ∑ m ∈ Finset.range n, (U m γ + HR.D84P.quad w (hess P J c R₀ N q h₂ k n x ch γ m))
  have hg (γ) : Real.exp (expo b ε P hor d J c R₀ N γ) * g γ = ∑ m : Fin n, (G m γ).re := by
    simp only [g, Finset.sum_range, Finset.mul_sum, hpt]
  have hgi : Integrable (fun γ => Real.exp (expo b ε P hor d J c R₀ N γ) * g γ) μ := by
    simp only [hg]
    exact integrable_finset_sum _ fun m _ => (hG m).re
  obtain ⟨l1,l2⟩ := law_int hD hs hZ hgi
  refine ⟨fun γ => hess P J c R₀ N q h₂ k n x ch γ, r, ?_, ?_, l1, ?_⟩
  · refine Eventually.of_forall fun γ => CrossTV.le (hess_cross q h₂ hloc hk hp ch (h8 _ _ _ (part_probes q h₂ hD k n x hp.mono ch)) hL γ) hδ
  · intro i j
    rw [Finset.sum_range]
    simp only [hr, abs_div, abs_of_pos hZ]
    rw [← Finset.sum_div, div_le_iff₀ hZ]
    calc ∑ m : Fin n, |((Z - Y) (duo (m,i) (m,j))).re| ≤ ∑ m : Fin n, ‖(Z - Y) (duo (m,i) (m,j))‖ :=
          Finset.sum_le_sum fun m _ => Complex.abs_re_le_norm _
      _ ≤ (Z - Y).mass := part_mass _ (fun m : Fin n => duo (m,i) (m,j)) fun m m' hh => congrArg Prod.fst (duo_inj hh).1
      _ ≤ η * z := hmass
      _ ≤ M * η * z := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hη hM) hZ.le
  · have key (m : Fin n) : z * e m = (∫ γ, (G m γ).re ∂μ) + z * HR.D84P.quad w (r m) := by
      have e1 : ((z * e m : ℝ) : ℂ) = ∑ i, ∑ j, (w i * w j : ℝ) * Z (duo (m,i) (m,j)) := by
        rw [he m m.isLt]; exact (hE w m).symm
      have e2 : ∑ i, ∑ j, (w i * w j : ℝ) * Z (duo (m,i) (m,j)) = (∫ γ, G m γ ∂μ) + ∑ i, ∑ j, (w i * w j : ℝ) * (Z - Y) (duo (m,i) (m,j)) := by
        rw [hGI, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (Z - Y) (duo (m,i) (m,j)) = Z (duo (m,i) (m,j)) - Y (duo (m,i) (m,j)) from rfl]
        ring
      have e3 := congrArg Complex.re (e1.trans e2)
      rw [Complex.ofReal_re, Complex.add_re] at e3
      have e4 : (∫ γ, G m γ ∂μ).re = ∫ γ, (G m γ).re ∂μ := (integral_re (hG m)).symm
      rw [e4] at e3
      rw [e3]
      congr 1
      unfold HR.D84P.quad
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_ofReal_mul, hr]
      field_simp
    have e5 : z * ∑ m ∈ Finset.range n, e m = z * ((∫ γ, g γ ∂Interface.law b ε P hor d J c R₀ N) + ∑ m ∈ Finset.range n, HR.D84P.quad w (r m)) := by
      rw [mul_add, l2]
      simp only [hg]
      have e6 : ∫ γ, ∑ m : Fin n, (G m γ).re ∂muB P J 0 ∅ = ∑ m : Fin n, ∫ γ, (G m γ).re ∂muB P J 0 ∅ :=
        integral_finset_sum _ fun m _ => (hG m).re
      rw [e6, Finset.sum_range, Finset.sum_range, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => key m
    exact mul_left_cancel₀ hZ.ne' e5

theorem unit_part : HR.Path.Part 1 (fun m => (m:ℝ)) 1 :=
  ⟨by simp, by simp, fun m _ => by push_cast; linarith, fun m _ => by push_cast; linarith⟩

theorem first_law (hD : D.Good) (h : Earlier b ε P hor d J c R₀ A N) (hm : AllMoments b ε P hor d J c R₀ N)
    (hs : AllMeasured b ε P hor d J c R₀ N) (hloc : Located b ε hor d q h₂ P J c R₀ N)
    {Cs δ₀ : ℝ} (h9 : H9w b ε P hor d J c R₀ N q h₂ Cs δ₀) (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
    {k : ℕ} (hk : k < J) (hi : AllEff b ε P hor d J c R₀ N q h₂ k) {η M : ℝ} {X : Responses d}
    (hex : Exact b ε hor d q h₂ P J c R₀ N k η X) (hM : 1 ≤ M) (i : Link d) : FirstJet (𝐐) k M η i (X.one i) := by
  let x : ℕ → ℝ := fun m => (m:ℝ)
  obtain ⟨Z, ⟨hZ,_,hmass⟩, hE, -⟩ := hex 1 x 1 unit_part 2
  have hE := hE rfl i
  rw [Fin.sum_univ_one] at hE
  let F := effI b ε hor d q h₂ P J c R₀ N (Wins.part 1 x 2) k
  let Y := Interface.effJ b ε P hor d J c R₀ (noRead J) ((Wins.part 1 x 2).O q h₂ k) ((Wins.part 1 x 2).V q h₂ k) N
  have hF := hi 1 x 1 unit_part 2 (one ((0 : Fin 1),i))
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left ((Jet.mass_nn _).trans hmass) hZ
  have x0 : x ((0 : Fin 1) : ℕ) = 0 := by simp [x]
  have x1 : x ((0 : Fin 1) + 1 : ℕ) = 1 := by simp [x]
  have hpt (γ : HB d J) : (F γ (one ((0 : Fin 1),i))).re = Real.exp (expo b ε P hor d J c R₀ N γ) *
      ((𝐐).inc (𝐐).K i k 0 1 γ + corr P J c R₀ N q h₂ k 0 1 2 i γ) := by
    have a := (integrand (γ := γ) q h₂ hD h.regular (C86.lists h) hm k 1 x 2 ((0 : Fin 1),i) (0,i)).1
    have a' := congrArg Complex.re a
    rw [Complex.re_ofReal_mul, show phase 2 = 1 from if_pos rfl, one_mul, Complex.ofReal_re] at a'
    refine a'.trans ?_
    unfold seg
    rw [x0, x1]
    congr 2
    exact (evs_inc (onLink i) k le_rfl zero_le_one γ.1).symm
  have hgi : Integrable (fun γ => Real.exp (expo b ε P hor d J c R₀ N γ) * ((𝐐).inc (𝐐).K i k 0 1 γ + corr P J c R₀ N q h₂ k 0 1 2 i γ)) (muB P J 0 ∅) := by
    refine Integrable.congr hF.re (Eventually.of_forall hpt)
  obtain ⟨l1,l2⟩ := law_int hD hs hZ hgi
  refine ⟨fun γ => corr P J c R₀ N q h₂ k 0 1 2 i γ, ((Z - Y) (one ((0 : Fin 1),i))).re / Interface.Zeff b ε P hor d J c R₀ N,
    Eventually.of_forall fun γ => corr_gap q h₂ hD h hm hloc h9 hν hδ hC hk i 2 0 1 le_rfl zero_le_one le_rfl γ, ?_, l1, ?_⟩
  · rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
    exact (Complex.abs_re_le_norm _).trans ((Jet.le_mass _ _).trans (hmass.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hη hM) hZ.le)))
  · refine mul_left_cancel₀ hZ.ne' ?_
    rw [mul_add, mul_div_cancel₀ _ hZ.ne']
    change _ = Interface.Zeff b ε P hor d J c R₀ N * (∫ γ, ((𝐐).inc (𝐐).K i k 0 1 γ + corr P J c R₀ N q h₂ k 0 1 2 i γ) ∂Interface.law b ε P hor d J c R₀ N) + _
    rw [l2]
    have e3 := congrArg Complex.re hE
    rw [Complex.ofReal_re] at e3
    rw [← e3, ← integral_congr_ae (Eventually.of_forall hpt : ∀ᵐ γ ∂muB P J 0 ∅, _)]
    have e4 : ∫ γ, (F γ (one ((0 : Fin 1),i))).re ∂muB P J 0 ∅ = (Y (one ((0 : Fin 1),i))).re := integral_re hF
    rw [e4]
    change _ = _ + (Z (one ((0 : Fin 1),i)) - Y (one ((0 : Fin 1),i))).re
    rw [Complex.sub_re]; ring

theorem varpi_half {Cs ν δ₀ : ℝ} (hR : 1 ≤ R₀) : HR.varpi Cs (1/2) ν δ₀ R₀ (1/2) ≤ δ₀ := by
  unfold HR.varpi
  have : |Real.log (1/2)| ^ ((1:ℝ)/4) < 1 := by
    refine Real.rpow_lt_one (abs_nonneg _) ?_ (by norm_num)
    rw [one_div, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
    linarith [Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)]
  rw [if_neg (by linarith), zero_add]
  exact min_le_left _ _

/-- `probes` of `Q84.Law` -/
theorem probes (hD : D.Good) (h : Earlier b ε P hor d J c R₀ A N) (hm : AllMoments b ε P hor d J c R₀ N)
    (hs : AllMeasured b ε P hor d J c R₀ N) (hloc : Located b ε hor d q h₂ P J c R₀ N) (h8 : AllH8 b ε P hor d J c R₀ N)
    (hL : FH.B86T.Large (FH.B86T.jetC c.Cv 0) (67+9+(0:ℕ)) c.ν R₀)
    {Cs δ₀ : ℝ} (h9 : H9w b ε P hor d J c R₀ N q h₂ Cs δ₀) (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs) (hR : 1 ≤ R₀)
    {k : ℕ} (hk : k < J) (hi : AllEff b ε P hor d J c R₀ N q h₂ k) {η M : ℝ} {X : Responses d}
    (hex : Exact b ε hor d q h₂ P J c R₀ N k η X) (hX : ExactBounds X M) (hM : 2 ≤ M)
    (hd : HR.dlt (FH.B86T.jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0 ≤ δ₀) : HR.D84P.Probes (𝐐) k M η δ₀ := by
  have hd' : HR.dlt (FH.B86T.jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0 ≤ M * δ₀ := hd.trans (le_mul_of_one_le_left hδ (by linarith))
  have grow {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (hp : HR.Path.Part n x δ) : ∀ m < n, 0 ≤ x m ∧ x m ≤ x (m+1) ∧ x (m+1) ≤ 1 := by
    have mono : ∀ i j, i ≤ j → j ≤ n → x i ≤ x j := by
      intro i j hij
      induction hij with
      | refl => exact fun _ => le_rfl
      | step _ ih => exact fun h => (ih (by omega)).trans (hp.mono _ (by omega))
    exact fun m hm => ⟨hp.z ▸ mono 0 m (by omega) hm.le, hp.mono m hm, hp.o ▸ mono (m+1) n hm le_rfl⟩
  refine ⟨X, ⟨?_, fun i => first_law q h₂ hD h hm hs hloc h9 hν hδ hC hk hi hex (by linarith) i, ?_, ?_⟩, hX⟩
  · refine Eventually.of_forall fun γ i => ?_
    have a := modulus q h₂ hD h hm hloc h9 hk i 0 (1/2) le_rfl (by norm_num) (by norm_num) (by norm_num) γ
    have a' := modulus q h₂ hD h hm hloc h9 hk i (1/2) 1 (by norm_num) (by norm_num) le_rfl (by norm_num) γ
    rw [show (1:ℝ)/2 - 0 = 1/2 by ring] at a
    rw [show (1:ℝ) - 1/2 = 1/2 by ring] at a'
    have v := varpi_half (Cs := Cs) (ν := c.ν) (δ₀ := δ₀) hR
    have s : (𝐐).inc (𝐐).Dl i k 0 1 γ = (𝐐).inc (𝐐).Dl i k 0 (1/2) γ + (𝐐).inc (𝐐).Dl i k (1/2) 1 γ := by
      unfold HR.Path.inc; ring
    rw [s]
    nlinarith
  · intro w n x δ _ _ hp
    have g := grow hp
    refine ⟨fun m γ => ∑ i, w i * corr P J c R₀ N q h₂ k (x m) (x (m+1)) 2 i γ, ?_, ?_⟩
    · refine Eventually.of_forall fun γ m hm' => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (corr_gap q h₂ hD h hm hloc h9 hν hδ hC hk i 2 _ _ (g m hm').1 (g m hm').2.1 (g m hm').2.2 γ) (abs_nonneg _)
    · refine second_law q h₂ hD h hm hs hloc h8 hL hk hi hex (by linarith) hd' hp 2 w _ _ (fun m hm' γ => ?_) (fun m _ => by rw [if_pos rfl])
      have inc (i : Link d) : (𝐐).inc (𝐐).K i k (x m) (x (m+1)) γ = evs (onLink i) k (x m) (x (m+1)) γ.1 :=
        evs_inc (onLink i) k (g m hm').1 (g m hm').2.1 γ.1
      have sq1 (i : Link d) : evs (fun a => chO q 2 a i ^ 2) k (x m) (x (m+1)) γ.1 = evs (onLink i) k (x m) (x (m+1)) γ.1 := by
        congr 1
        funext a
        change onLink i a ^ 2 = onLink i a
        unfold onLink
        split
        · split <;> norm_num
        · norm_num
      unfold rawU HR.Path.X
      simp only [inc, sq1, show sg 2 = 1 from if_pos rfl, one_mul, ← Finset.sum_add_distrib, ← mul_add]
      rfl
  · intro bb w n x δ hp
    have g := grow hp
    let ch : Fin 3 := if bb then 0 else 1
    have c2 : ch ≠ 2 := by cases bb <;> simp [ch]
    have cb : decide (ch = 0) = bb := by cases bb <;> simp [ch]
    refine ⟨fun m i γ => evs (fun a => chO q ch a i ^ 2) k (x m) (x (m+1)) γ.1, ?_, ?_⟩
    · refine Eventually.of_forall fun γ m hm' i => ?_
      rw [show (𝐐).inc (𝐐).K i k (x m) (x (m+1)) γ = evs (onLink i) k (x m) (x (m+1)) γ.1 from
        evs_inc (onLink i) k (g m hm').1 (g m hm').2.1 γ.1]
      refine (le_abs_self _).trans (evs_abs (fun a => ?_) _ _ _ _)
      rw [abs_pow, show (4:ℝ) * onLink i a = (2 * onLink i a) ^ 2 by
        unfold onLink; split
        · split <;> norm_num
        · norm_num]
      exact pow_le_pow_left₀ (abs_nonneg _) (chO_le q ch a i) 2
    · refine second_law q h₂ hD h hm hs hloc h8 hL hk hi hex (by linarith) hd' hp ch w _ _ (fun m hm' γ => ?_) (fun m _ => by rw [if_neg c2, cb])
      have inc (i : Link d) : (𝐐).inc (HR.D84P.field (𝐐) bb) i k (x m) (x (m+1)) γ = seg P J c R₀ N q h₂ k x ch m i γ := by
        cases bb
        · exact wch_inc q h₂ hD h hm hloc h9 hν hδ hC k 1 i _ _ (g m hm').1 (g m hm').2.1 γ
        · exact wch_inc q h₂ hD h hm hloc h9 hν hδ hC k 0 i _ _ (g m hm').1 (g m hm').2.1 γ
      unfold rawU HR.Path.X
      simp only [inc, show sg ch = -1 from if_neg c2]
      ring

#print axioms second_law
#print axioms first_law
#print axioms probes
end FH.C86Q
