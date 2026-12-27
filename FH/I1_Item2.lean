/-
I1_Item2. `V84K.ItemAV` for n = 2: the block u{0,3} R A' (term 3 of H.13).
Pointwise at the retained histories: all bins, bonds and signs = Σ_α `avValue` of
the kernels `ZA` + the error `EA`; `ZA` is a `PairRep` of cost F α; the error
tends to 0 and is dominated by a multiple of the number of events.
-/
import FH.I1_AV

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.I1
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.V84K FH.Q84.Need FH.J86M
open FH.K8 (dc dc_mem near_cut on_lab avB_int Se Se_nn law_four)
open FH.K9 (Vt ucell rawk ctime)
open FH.I7 (Ga Gc dc_ucell vt_bd vt_meas)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ A : ℝ} {N : ℕ} (h₂ : 2 ≤ d)
  (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
local notation "ρ3" => FH.W17.ro3 b ε hor d h₂
local notation "τ3" => FH.W17.ve3 b ε hor d h₂
local notation "a3" => (fun e : Link d => ((0,e) : FH.W17.Ev3 d))
local notation "𝐐" => path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂

set_option maxHeartbeats 1000000

/-- centred column of the function α at the site y -/
def wc (α : Lab' b ε P hor d J c R₀ N) (y : HI.Site d) (i : Link d) : ℝ := f i y - f i ((book F hF).center α).1
/-- centred current -/
def cu (α : Lab' b ε P hor d J c R₀ N) (y : HI.Site d) (γ : HB d J) (κ : ℕ) (s t : ℝ) : ℝ := (𝐐).X (𝐐).A (wc F hF f α y) κ s t γ

/-- the kernel for one pair of signs -/
def ZAs (m : ℕ) (s s' : Bool) (α : Lab' b ε P hor d J c R₀ N) (i : AV d J) (γ : HB d J) : ℂ :=
  S2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' (fun k => if ucell J m k = i.1.1.2 then Gc b ε P hor c R₀ N f o m γ (idx i.1).1 s k else 0)
    (gz J m s' i.2.2 0 (cu h₂ F hF f α i.2.1 γ i.2.2)) α (idx i.1).1 i.2.1 γ
/-- **the kernel** -/
def ZA (m : ℕ) (α : Lab' b ε P hor d J c R₀ N) (i : AV d J) (γ : HB d J) : ℂ := avB fun s s' => ZAs h₂ F hF f o m s s' α i γ
/-- the error for one function, bond, density label -/
def EAs (m : ℕ) (s s' : Bool) (α : Lab' b ε P hor d J c R₀ N) (e : Link d) (y : J86.Cell d J) (γ : HB d J) : ℂ :=
  S2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' (fun k => Ga b ε P hor c R₀ N f o m γ e s k - Gc b ε P hor c R₀ N f o m γ e s k)
      (gz J m s' y.2 0 (cu h₂ F hF f α y.1 γ y.2)) α e y.1 γ +
  (S2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' (Ga b ε P hor c R₀ N f o m γ e s) (gz J m s' y.2 1 (cu h₂ F hF f α y.1 γ y.2)) α e y.1 γ +
   S2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' (Ga b ε P hor c R₀ N f o m γ e s) (gz J m s' y.2 2 (cu h₂ F hF f α y.1 γ y.2)) α e y.1 γ)

section point
variable [Fintype (Lab' b ε P hor d J c R₀ N)]

omit [Fintype (Lab' b ε P hor d J c R₀ N)] in
theorem reorder {X B K Y : Type*} [Fintype X] [Fintype B] [Fintype K] [Fintype Y] (g : ((X × K) × B) × (Y × K) → ℂ) :
    ∑ e : X × B, ∑ y, ∑ κ, ∑ κ', g (((e.1,κ'),e.2),(y,κ)) = ∑ i, g i := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun bo _ => ?_
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Finset.sum_comm

/-- algebra of one function -/
theorem one_fun {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (s s' : Bool) {γ : HB d J} (hγ : γ ∈ Tz d J)
    (hz : ∀ s s' (k l : Fin (m^2)), ZeroT b ε P hor d J c R₀ N (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2))))
    (α : Lab' b ε P hor d J c R₀ N) :
    ∑ e, ∑ e', ∑ k, ∑ l, (∑ y, (f e' y : ℂ) * c2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' k l α e y γ) *
        Ga b ε P hor c R₀ N f o m γ e s k * (Complex.I * (Am b ε P hor c R₀ N h₂ m e' l γ : ℂ)) =
      ∑ i : AV d J, ZAs h₂ F hF f o m s s' α i γ + ∑ e, ∑ y : J86.Cell d J, EAs h₂ F hF f o m s s' α e y γ := by
  -- centre
  have ctr (e e' : Link d) (k l) : ∑ y, (f e' y : ℂ) * c2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' k l α e y γ =
      ∑ y, (wc F hF f α y e' : ℂ) * c2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' k l α e y γ := by
    unfold wc
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [c2_zero (hz s s' k l) α e hγ, mul_zero, sub_zero]
  have e1 (e : Link d) : ∑ e', ∑ k, ∑ l, (∑ y, (f e' y : ℂ) * c2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' k l α e y γ) *
        Ga b ε P hor c R₀ N f o m γ e s k * (Complex.I * (Am b ε P hor c R₀ N h₂ m e' l γ : ℂ)) =
      ∑ y, S2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' (Ga b ε P hor c R₀ N f o m γ e s)
        (fun l => ∑ κ : Fin J, ∑ z, gz J m s' κ z (cu h₂ F hF f α y γ κ) l) α e y γ := by
    unfold S2
    rw [Finset.sum_comm (s := Finset.univ (α := HI.Site d)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ctr, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := Finset.univ (α := HI.Site d))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← part_split hm0 hd s' (fun κ => cu h₂ F hF f α y γ κ) l]
    unfold cu HR.Path.X Am
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e' _ => by ring
  have e2 (e : Link d) (y : HI.Site d) : S2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' (Ga b ε P hor c R₀ N f o m γ e s)
        (fun l => ∑ κ : Fin J, ∑ z, gz J m s' κ z (cu h₂ F hF f α y γ κ) l) α e y γ =
      ∑ κ : Fin J, (∑ κ' : Fin J, ZAs h₂ F hF f o m s s' α (((e.1,κ'),e.2),(y,κ)) γ + EAs h₂ F hF f o m s s' α e (y,κ) γ) := by
    rw [S2_sum Finset.univ m s s' _ (fun κ : Fin J => fun l => ∑ z, gz J m s' κ z (cu h₂ F hF f α y γ κ) l)]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [S2_sum Finset.univ m s s' _ (fun z : Fin 3 => gz J m s' κ z (cu h₂ F hF f α y γ κ)), Fin.sum_univ_three]
    have c0 := S2_cells (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) (ρ := ρ3) (τ := τ3) (a := a3) hm0 hd s s'
      (Gc b ε P hor c R₀ N f o m γ e s) (gz J m s' κ 0 (cu h₂ F hF f α y γ κ)) α e y γ
    have c1 := S2_sub (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) (ρ := ρ3) (τ := τ3) (a := a3) m s s'
      (Ga b ε P hor c R₀ N f o m γ e s) (Gc b ε P hor c R₀ N f o m γ e s) (gz J m s' κ 0 (cu h₂ F hF f α y γ κ)) α e y γ
    have c0' : ∑ κ' : Fin J, ZAs h₂ F hF f o m s s' α (((e.1,κ'),e.2),(y,κ)) γ =
      S2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' (Gc b ε P hor c R₀ N f o m γ e s) (gz J m s' κ 0 (cu h₂ F hF f α y γ κ)) α e y γ := c0.symm
    rw [c0']
    unfold EAs
    rw [← c1]
    ring
  simp only [e1, e2]
  simp only [Finset.sum_add_distrib]
  rw [reorder (fun i : AV d J => ZAs h₂ F hF f o m s s' α i γ)]
  congr 1
  exact Finset.sum_congr rfl fun e _ => (Fintype.sum_prod_type (fun y : J86.Cell d J => EAs h₂ F hF f o m s s' α e y γ)).symm

theorem avB_add (g g' : Bool → Bool → ℂ) : (avB fun s s' => g s s' + g' s s') = avB g + avB g' := by
  unfold avB; simp only [Finset.sum_add_distrib]; ring
theorem pull {ι : Type*} [Fintype ι] (X : ι → ℂ) (G H : ℂ) : (∑ α, X α) * G * H = ∑ α, X α * G * H := by
  rw [Finset.sum_mul, Finset.sum_mul]

/-- **the identity at one history** -/
theorem two_eq {Cs δ₀ : ℝ} (hD : D.Good) (h : RQ.EarlierT b ε P hor d J c R₀ A N)
    (hm : AllMom b ε P hor d J c R₀ N) (hloc : LocT b ε hor d (FH.W14.coupA b ε hor d h₂) h₂ P J c R₀ N) (h9 : FH.C86Q.Wire.H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀)
    (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs) {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) {γ : HB d J} (hγ : γ ∈ Tz d J)
    (hz : ∀ s s' (k l : Fin (m^2)), ZeroT b ε P hor d J c R₀ N (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2)))) :
    (avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o a3 m s s' e e' k l 2 γ) =
      ∑ α : Lab' b ε P hor d J c R₀ N, ∑ i : AV d J, ZA h₂ F hF f o m α i γ +
        avB fun s s' => ∑ α : Lab' b ε P hor d J c R₀ N, ∑ e, ∑ y : J86.Cell d J, EAs h₂ F hF f o m s s' α e y γ := by
  have e1 (s s' : Bool) : ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o a3 m s s' e e' k l 2 γ =
      ∑ α : Lab' b ε P hor d J c R₀ N, ∑ i : AV d J, ZAs h₂ F hF f o m s s' α i γ + ∑ α : Lab' b ε P hor d J c R₀ N, ∑ e, ∑ y : J86.Cell d J, EAs h₂ F hF f o m s s' α e y γ := by
    refine Eq.trans ?_ (Finset.sum_add_distrib (s := Finset.univ (α := Lab' b ε P hor d J c R₀ N)))
    refine Eq.trans ?_ (Finset.sum_congr rfl fun α _ => one_fun h₂ F hF f o hm0 hd s s' hγ hz α)
    simp only [i4_two h₂ hD h hm hloc h9 hν hδ hC f o hm0 hd s s' _ _ _ _ hγ, pull]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  simp only [e1]
  unfold ZA
  rw [avB_add]
  congr 1
  rw [avB_sum]
  exact Finset.sum_congr rfl fun α _ => avB_sum _ _
end point

/-! ### the kernel -/
theorem ZA_zero (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) (hden : DenLoc b ε P hor d J c R₀ N) {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m)
    (α : Lab' b ε P hor d J c R₀ N) {i : AV d J} {γ : HB d J} (hγ : γ ∈ Tz d J) (hi : i ∉ avLabels ((book F hF).X α)) : ZA h₂ F hF f o m α i γ = 0 := by
  have sl := FH.W17.slopes3 (b := b) (ε := ε) (hor := hor) (d := d) h₂
  have lc := FH.W14.coupA_local b ε hor d h₂
  have M0 : 0 < m^2 := by positivity
  have dM : J ∣ m^2 := dvd_pow hd two_ne_zero
  obtain ⟨⟨⟨x,κ⟩,bo⟩,⟨y,κ'⟩⟩ := i
  suffices H : ∀ s s', ZAs h₂ F hF f o m s s' α (((x,κ),bo),(y,κ')) γ = 0 by
    unfold ZA avB; simp [H]
  intro s s'
  unfold ZAs S2
  refine Finset.sum_eq_zero fun k _ => ?_
  dsimp only
  by_cases hk : ucell J m k = κ
  swap
  · rw [if_neg hk, zero_mul]
  rw [Finset.sum_eq_zero, mul_zero, mul_zero]
  intro l _
  unfold gz
  by_cases hl : l ∈ part J m s' κ' 0
  swap
  · rw [if_neg hl]; simp
  suffices c2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' k l α (x,bo) y γ = 0 by
    change _ * c2 b ε P hor c R₀ N ρ3 τ3 a3 m s s' k l α (x,bo) y γ = 0
    rw [this, mul_zero]
  by_contra hne
  refine hi (Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨cl_units ?_, Finset.mem_univ _⟩, cl_units ?_⟩)
  · by_contra hc
    have e : dc J (lft J (m^2) k) = κ := Fin.ext ((dc_ucell hm0 hd k).trans hk)
    rw [← e] at hc
    exact hne (hev _ _ _ _ _ _ (near_cut sl.ao sl.av lc M0 dM k (x,bo)) α.1 hc γ hγ ∅ _ ⟨0, by simp⟩)
  · by_contra hc
    have g := inner_time κ'.isLt hl
    exact hne (hden _ (u4_mem J m s s' k l) _ _ true (vP d y) κ' g.1 g.2 α.1 hc γ hγ ∅ _ ⟨3, by simp⟩)

section bounds
variable {Cs δ₀ : ℝ} (hD : D.Good) (h : RQ.EarlierT b ε P hor d J c R₀ A N)
  (hm : AllMom b ε P hor d J c R₀ N) (hloc : LocT b ε hor d (FH.W14.coupA b ε hor d h₂) h₂ P J c R₀ N) (h9 : FH.C86Q.Wire.H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
  (hr : Relates 8 b ε P hor d J c R₀ N) (h8 : LDom b ε P hor d J c R₀ N 8 F)
include hD h hm hloc h9 hν hδ hC hr h8

theorem ZA_rep {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (he : Ev b ε hor d J (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2))))
    {γ : HB d J} (hγ : γ ∈ Tz d J) {Kt : ℝ} (row : ∀ e u, ‖Vt b ε P hor J c R₀ N (f e) u γ - o e‖ ≤ Kt) {K : ℝ} (hK : 1 ≤ K)
    (α : Lab' b ε P hor d J c R₀ N) (i : AV d J) :
    PairRep (fun s t => field 𝐐 f o (idx i.1) s t γ) (fun s t => column 𝐐 f ((book F hF).center α).1 i.2 s t γ) (ZA h₂ F hF f o m α i γ) (K * (book F hF).mass α) := by
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  obtain ⟨⟨⟨x,κ⟩,bo⟩,⟨y,κ'⟩⟩ := i
  have fe {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (t : ℝ) : Vt b ε P hor J c R₀ N (f (x,bo)) (κ + σ) γ - o (x,bo) = (field 𝐐 f o (idx ((x,κ),bo)) σ t γ : ℂ) := by
    rw [FH.K9.Vt_cell hD h₂ κ ⟨h0,h1⟩, ← Complex.ofReal_sub]; rfl
  have bG : Bounds (fun s t => field 𝐐 f o (idx ((x,κ),bo)) s t γ) Kt := fun s t h0 h1 h2 => by
    have := row (x,bo) (κ + s)
    rwa [fe h0 (h1.trans h2) t, Complex.norm_real, Real.norm_eq_abs] at this
  have bH : Bounds (fun s t => column 𝐐 f ((book F hF).center α).1 (y,κ') s t γ) (W1 (wc F hF f α y) * Ab Cs c.ν δ₀ R₀ γ) := fun s t h0 h1 h2 =>
    X_le (FH.W14.coupA b ε hor d h₂) h₂ (wc F hF f α y) κ' s t γ fun e => inc_le (FH.W14.coupA b ε hor d h₂) h₂ hD h hm hloc h9 hν hδ hC hγ e κ'.isLt h0 h1 h2
  have F0 := hF α.1
  refine FH.I6.rep_of_controls bG bH (mul_nonneg (zero_le_one.trans hK) F0) fun B C hB hC' => ?_
  have p0 := mul_nonneg hB.nonneg hC'.nonneg
  refine le_trans (avB_norm fun s s' => S2_le (B := B) (bb := C) hr h8 he hB.nonneg (fun k => ?_) ?_ α _ _ hγ) (?_ : B * (C * F α.1) ≤ _)
  · dsimp only
    split_ifs with hk
    · obtain ⟨c0,c1⟩ := FH.K9.ctime_mem (ucell J m k) (rawk J m 1 s k)
      rw [hk] at c0 c1
      have q := hB (ctime κ (rawk J m 1 s k) - κ) 1 (by linarith) (by linarith) le_rfl
      have e := fe (σ := ctime κ (rawk J m 1 s k) - κ) (by linarith) (by linarith) 1
      rw [add_sub_cancel] at e
      unfold Gc
      rw [hk]
      change ‖Vt b ε P hor J c R₀ N (f (x,bo)) _ γ - o (x,bo)‖ ≤ B
      rw [e, Complex.norm_real, Real.norm_eq_abs]; exact q
    · rw [norm_zero]; exact hB.nonneg
  · exact fun I hI => grid_sum hJ hm0 hd s' κ'.isLt 0 (X_inc (FH.W14.coupA b ε hor d h₂) h₂ (wc F hF f α y) κ' γ) hC' I hI
  · change _ ≤ K * F α.1 * (B * C)
    nlinarith [mul_nonneg p0 F0]

/-- total mass of the columns -/
def MM [Fintype (Lab' b ε P hor d J c R₀ N)] : ℝ := ∑ α : Lab' b ε P hor d J c R₀ N, ∑ e : Link d, ∑ y : J86.Cell d J, W1 (wc F hF f α y.1) * F α.1
omit hD h hm hloc h9 hν hδ hC hr h8 in
theorem MM_nn [Fintype (Lab' b ε P hor d J c R₀ N)] : 0 ≤ MM F hF f := by
  unfold MM
  exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (W1_nn _) (hF _)

theorem EA_le [Fintype (Lab' b ε P hor d J c R₀ N)] {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (he : Ev b ε hor d J (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2))))
    {γ : HB d J} (hγ : γ ∈ Tz d J)
    (hS : ∀ (w : Link d → ℝ) (κ : ℕ), κ < J → ∀ (s : Bool) (z : Fin 3), z ≠ 0 →
      Part (gz J m s κ z fun s t => (𝐐).X (𝐐).A w κ s t γ) (fun l : Fin (m^2) => FH.V84S.pt J m 1 s l) (W1 w * Se Cs c.ν δ₀ R₀ (J/m) γ))
    {Kt δ : ℝ} (K0 : 0 ≤ Kt) (d0 : 0 ≤ δ) (hK : ∀ e s (k : Fin (m^2)), ‖Ga b ε P hor c R₀ N f o m γ e s k‖ ≤ Kt)
    (hd' : ∀ e s (k : Fin (m^2)), ‖Ga b ε P hor c R₀ N f o m γ e s k - Gc b ε P hor c R₀ N f o m γ e s k‖ ≤ δ) :
    ‖avB fun s s' => ∑ α : Lab' b ε P hor d J c R₀ N, ∑ e, ∑ y : J86.Cell d J, EAs h₂ F hF f o m s s' α e y γ‖ ≤
      MM F hF f * (δ * Ab Cs c.ν δ₀ R₀ γ + 2 * Kt * Se Cs c.ν δ₀ R₀ (J/m) γ) := by
  refine avB_norm fun s s' => ?_
  unfold MM
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)))
  have g0 := S2_le (a := a3) (s := s) hr h8 he d0 (hd' e s) (part_all (FH.W14.coupA b ε hor d h₂) h₂ hD h hm hloc h9 hν hδ hC hγ (wc F hF f α y.1) y.2.isLt hm0 hd s' 0) α e y.1 hγ
  have g1 := S2_le (a := a3) (s := s) hr h8 he K0 (hK e s) (hS (wc F hF f α y.1) y.2 y.2.isLt s' 1 (by decide)) α e y.1 hγ
  have g2 := S2_le (a := a3) (s := s) hr h8 he K0 (hK e s) (hS (wc F hF f α y.1) y.2 y.2.isLt s' 2 (by decide)) α e y.1 hγ
  unfold EAs
  refine (norm_add_le _ _).trans ((add_le_add g0 ((norm_add_le _ _).trans (add_le_add g1 g2))).trans (le_of_eq (by ring)))
end bounds
end FH.I1
#print axioms FH.I1.ZA_rep
#print axioms FH.I1.EA_le
#print axioms FH.I1.ZA_zero
#print axioms FH.I1.two_eq
