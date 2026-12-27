/-
RQ_S1. `V84K.Item1` (term 2 of H.13, the block u{1,3} A A') for `coupA`, `ro3`, `ve3`, from RQ_VV.
At a retained history the sum over bonds, bins and signs is Σ_α Σ_i Σ_{z,z'} Vz (`total`). z = z' = 0 (bins whose actual time lies in
their unit cell) is the representation, a `PairRep` of cost F α (`V_rep`). Every other part costs at most const * Ab * Se (`rest_le`)
and tends to 0 in mean by dominated convergence.
  item1   for the actual model     s1   `NeedAt rk b cst hor S1`     s1U, sav3U   the forms for all constants
-/
import FH.RQ_VV
import FH.RQ_Swap
import FH.I7_Item
import FH.W14_Meas

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.RQ.VV
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.V84K FH.Q84.Need FH.J86M FH.I1
open FH.K8 (on_lab avB_int Se Se_nn law_four)
open FH.K9 (ucell)
open FH.W13.Phys (nE)
open _root_.RQ (EarlierT)
open FH.C86Q.Wire (H9T)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ A : ℝ} {N : ℕ} (h₂ : 2 ≤ d)
local notation "ρ3" => FH.W17.ro3 b ε hor d h₂
local notation "τ3" => FH.W17.ve3 b ε hor d h₂
local notation "𝐐" => path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂

variable (b ε P hor J c R₀ N) in
/-- the zero site sums at all sample times -/
def ZZ (m : ℕ) : Prop := ∀ s s' (k l : Fin (m^2)), ZeroT b ε P hor d J c R₀ N (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l))
  (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2)))

theorem regroup {Y K Z : Type} [Fintype Y] [Fintype K] [Fintype Z] (g : Y → K → Z → Y → K → Z → ℂ) :
    ∑ y, ∑ y', ∑ p : K × Z, ∑ p' : K × Z, g y p.1 p.2 y' p'.1 p'.2 =
      ∑ i : (Y × K) × (Y × K), ∑ z, ∑ z', g i.1.1 i.1.2 z i.2.1 i.2.2 z' := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun y' _ => Finset.sum_comm

/-- the bonds are summed into the columns -/
theorem collect {Y L K : Type} [Fintype Y] [Fintype L] [Fintype K] (f : L → Y → ℝ) (B : L → K → ℝ) (M : K → K → Y → Y → ℂ) :
    ∑ e, ∑ e', ∑ k, ∑ l, (∑ y, ∑ y', (f e y : ℂ) * ((f e' y' : ℂ) * M k l y y')) * (Complex.I * (B e k : ℂ)) * (Complex.I * (B e' l : ℂ)) =
      -∑ k, ∑ l, ∑ y, ∑ y', ((∑ e, f e y * B e k : ℝ) : ℂ) * (((∑ e, f e y' * B e l : ℝ) : ℂ) * M k l y y') := by
  rw [shuf4, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.sum_mul]
  rw [shuf4, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y' _ => ?_
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  linear_combination ((f e y : ℂ) * (f e' y' : ℂ) * M k l y y' * (B e k : ℂ) * (B e' l : ℂ)) * Complex.I_mul_I

/-- the algebra of one function: collect, centre, split by cells and parts -/
theorem alg {Y L K C Z : Type} [Fintype Y] [Fintype L] [Fintype K] [Fintype C] [Fintype Z] (f : L → Y → ℝ) (B : L → K → ℝ) (M : K → K → Y → Y → ℂ)
    (h1 : ∀ k l y', ∑ y, M k l y y' = 0) (h2 : ∀ k l y, ∑ y', M k l y y' = 0) (x0 : Y) (g g' : Y → C → Z → K → ℝ)
    (hg : ∀ y k, ∑ e, f e y * B e k - ∑ e, f e x0 * B e k = ∑ p : C × Z, g y p.1 p.2 k)
    (hg' : ∀ y k, ∑ e, f e y * B e k - ∑ e, f e x0 * B e k = ∑ p : C × Z, g' y p.1 p.2 k) :
    ∑ e, ∑ e', ∑ k, ∑ l, (∑ y, ∑ y', (f e y : ℂ) * ((f e' y' : ℂ) * M k l y y')) * (Complex.I * (B e k : ℂ)) * (Complex.I * (B e' l : ℂ)) =
      ∑ i : (Y × C) × (Y × C), ∑ z, ∑ z', -∑ k, ∑ l, (g i.1.1 i.1.2 z k : ℂ) * ((g' i.2.1 i.2.2 z' l : ℂ) * M k l i.1.1 i.2.1) := by
  rw [collect, ← regroup fun y κ z y' κ' z' => -∑ k, ∑ l, (g y κ z k : ℂ) * ((g' y' κ' z' l : ℂ) * M k l y y')]
  simp only [Finset.sum_neg_distrib]
  congr 1
  have e (k l) : ∑ y, ∑ y', ((∑ e, f e y * B e k : ℝ) : ℂ) * (((∑ e, f e y' * B e l : ℝ) : ℂ) * M k l y y') =
      ∑ y, ∑ y', ((∑ p : C × Z, g y p.1 p.2 k : ℝ) : ℂ) * (((∑ p : C × Z, g' y' p.1 p.2 l : ℝ) : ℂ) * M k l y y') := by
    rw [← cent (M k l) (h1 k l) (h2 k l) (fun y => ((∑ e, f e y * B e k : ℝ) : ℂ)) (fun y => ((∑ e, f e y * B e l : ℝ) : ℂ))
      ((∑ e, f e x0 * B e k : ℝ) : ℂ) ((∑ e, f e x0 * B e l : ℝ) : ℂ)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, hg, hg']
  simp only [e]
  rw [shuf4]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [shuf4]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]

/-- the centred increment over a bin, by cells and parts -/
theorem cell_sum {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (s : Bool) (f : Link d → HI.Site d → ℝ) (x0 y : HI.Site d) (γ : HB d J) (k : Fin (m^2)) :
    ∑ e, f e y * Am b ε P hor c R₀ N h₂ m e k γ - ∑ e, f e x0 * Am b ε P hor c R₀ N h₂ m e k γ =
      ∑ p : Fin J × Fin 3, gz J m s p.1 p.2 (Cw b ε P hor c R₀ N h₂ f x0 y p.1 γ) k := by
  refine Eq.trans ?_ ((part_split hm0 hd s (fun κ => Cw b ε P hor c R₀ N h₂ f x0 y κ γ) k).trans
    (Fintype.sum_prod_type fun p : Fin J × Fin 3 => gz J m s p.1 p.2 (Cw b ε P hor c R₀ N h₂ f x0 y p.1 γ) k).symm)
  unfold Cw HR.Path.X Am
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- one function -/
theorem one_fun {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (s s' : Bool) (f : Link d → HI.Site d → ℝ) (x0 : HI.Site d) {γ : HB d J} (hγ : γ ∈ Tz d J)
    (hz : ZZ b ε P hor J c R₀ N h₂ m) (α : Lab' b ε P hor d J c R₀ N) :
    ∑ e, ∑ e', ∑ k, ∑ l, (∑ y, ∑ y', (f e y : ℂ) * ((f e' y' : ℂ) * d2 b ε P hor c R₀ N ρ3 τ3 m s s' k l α y y' γ)) *
        (Complex.I * (Am b ε P hor c R₀ N h₂ m e k γ : ℂ)) * (Complex.I * (Am b ε P hor c R₀ N h₂ m e' l γ : ℂ)) =
      ∑ i : VV d J, ∑ z, ∑ z', -S b ε P hor c R₀ N ρ3 τ3 m s s' (gz J m s i.1.2 z (Cw b ε P hor c R₀ N h₂ f x0 i.1.1 i.1.2 γ))
        (gz J m s' i.2.2 z' (Cw b ε P hor c R₀ N h₂ f x0 i.2.1 i.2.2 γ)) α i.1.1 i.2.1 γ := by
  unfold S
  exact alg f (fun e k => Am b ε P hor c R₀ N h₂ m e k γ) (fun k l y y' => d2 b ε P hor c R₀ N ρ3 τ3 m s s' k l α y y' γ)
    (fun k l y' => d2_left (hz s s' k l) α y' hγ) (fun k l y => d2_right (hz s s' k l) α y hγ) x0
    (fun y (κ : Fin J) z => gz J m s κ z (Cw b ε P hor c R₀ N h₂ f x0 y κ γ)) (fun y (κ : Fin J) z => gz J m s' κ z (Cw b ε P hor c R₀ N h₂ f x0 y κ γ))
    (fun y k => cell_sum h₂ hm0 hd s f x0 y γ k) (fun y k => cell_sum h₂ hm0 hd s' f x0 y γ k)

section point
variable [Fintype (Lab' b ε P hor d J c R₀ N)] (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) (f : Link d → HI.Site d → ℝ)

/-- **the kernel of the representation** -/
def V1 (m : ℕ) (α : Lab' b ε P hor d J c R₀ N) (i : VV d J) (γ : HB d J) : ℂ := Vz b ε P hor c R₀ N h₂ f ((book F hF).center α).1 m α i 0 0 γ
/-- the edge parts -/
def Rs (m : ℕ) (α : Lab' b ε P hor d J c R₀ N) (i : VV d J) (γ : HB d J) : ℂ :=
  ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).erase (0,0), Vz b ε P hor c R₀ N h₂ f ((book F hF).center α).1 m α i p.1 p.2 γ

variable {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N)
  (hm : AllMom b ε P hor d J c R₀ N) (hloc : LocT b ε hor d (FH.W14.coupA b ε hor d h₂) h₂ P J c R₀ N)
  (h9 : H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)

include hD h hm hloc h9 hν hδ hC in
/-- **the identity at one history** -/
theorem total (o : Link d → ℝ) {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) {γ : HB d J} (hγ : γ ∈ Tz d J) (hz : ZZ b ε P hor J c R₀ N h₂ m) :
    (avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o (fun e => (0,e)) m s s' e e' k l 1 γ) =
      ∑ α : Lab' b ε P hor d J c R₀ N, ∑ i, V1 h₂ F hF f m α i γ + ∑ α : Lab' b ε P hor d J c R₀ N, ∑ i, Rs h₂ F hF f m α i γ := by
  have e1 (s s' : Bool) : ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o (fun e => (0,e)) m s s' e e' k l 1 γ =
      ∑ α : Lab' b ε P hor d J c R₀ N, ∑ i : VV d J, ∑ z, ∑ z', -S b ε P hor c R₀ N ρ3 τ3 m s s' (gz J m s i.1.2 z (Cw b ε P hor c R₀ N h₂ f ((book F hF).center α).1 i.1.1 i.1.2 γ))
        (gz J m s' i.2.2 z' (Cw b ε P hor c R₀ N h₂ f ((book F hF).center α).1 i.2.1 i.2.2 γ)) α i.1.1 i.2.1 γ := by
    refine Eq.trans ?_ (Finset.sum_congr rfl fun α _ => one_fun h₂ hm0 hd s s' f ((book F hF).center α).1 hγ hz α)
    simp only [i4_one h₂ hD h hm hloc h9 hν hδ hC f o hm0 hd s s' _ _ _ _ hγ, Finset.sum_mul (s := Finset.univ (α := Lab' b ε P hor d J c R₀ N))]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  simp only [e1]
  rw [← Finset.sum_add_distrib, V84S.avB_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib, V84S.avB_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold V1 Rs
  rw [Finset.add_sum_erase Finset.univ (fun p : Fin 3 × Fin 3 => Vz b ε P hor c R₀ N h₂ f ((book F hF).center α).1 m α i p.1 p.2 γ) (Finset.mem_univ (0,0)),
    Fintype.sum_prod_type, V84S.avB_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [V84S.avB_sum]
  rfl

/-- total mass of the columns -/
def Mt : ℝ := ∑ α : Lab' b ε P hor d J c R₀ N, ∑ i : VV d J, 9 * (W1 (fun e => f e i.1.1 - f e ((book F hF).center α).1) *
  W1 (fun e => f e i.2.1 - f e ((book F hF).center α).1) * F α.1)
theorem Mt_nn : 0 ≤ Mt F hF f := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun _ _ =>
  mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (W1_nn _) (W1_nn _)) (hF _))

variable (hr : Relates 8 b ε P hor d J c R₀ N) (h8 : LDom b ε P hor d J c R₀ N 8 F)

include hD h hm hloc h9 hν hδ hC hr h8 in
/-- the edge parts are small -/
theorem rest_le {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (he : Ev b ε hor d J (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2))))
    {γ : HB d J} (hγ : γ ∈ Tz d J)
    (hS : ∀ (w : Link d → ℝ) (κ : ℕ), κ < J → ∀ (s : Bool) (z : Fin 3), z ≠ 0 →
      Part (gz J m s κ z fun s t => (𝐐).X (𝐐).A w κ s t γ) (fun l : Fin (m^2) => FH.V84S.pt J m 1 s l) (W1 w * Se Cs c.ν δ₀ R₀ (J/m) γ)) :
    ‖∑ α : Lab' b ε P hor d J c R₀ N, ∑ i, Rs h₂ F hF f m α i γ‖ ≤ Mt F hF f * (Ab Cs c.ν δ₀ R₀ γ * Se Cs c.ν δ₀ R₀ (J/m) γ) := by
  have A0 := Ab_nn Cs c.ν δ₀ R₀ γ
  have S0 : 0 ≤ Se Cs c.ν δ₀ R₀ (J/m) γ := Se_nn ..
  unfold Mt
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let w := fun e => f e i.1.1 - f e ((book F hF).center α).1
  let w' := fun e => f e i.2.1 - f e ((book F hF).center α).1
  have all (w : Link d → ℝ) (κ : Fin J) (z : Fin 3) (s : Bool) := part_all (FH.W14.coupA b ε hor d h₂) h₂ hD h hm hloc h9 hν hδ hC hγ w κ.isLt hm0 hd s z
  have T0 : 0 ≤ W1 w * W1 w' * F α.1 * (Ab Cs c.ν δ₀ R₀ γ * Se Cs c.ν δ₀ R₀ (J/m) γ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (W1_nn _) (W1_nn _)) (hF _)) (mul_nonneg A0 S0)
  have one (p : Fin 3 × Fin 3) (hp : p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).erase (0,0)) :
      ‖Vz b ε P hor c R₀ N h₂ f ((book F hF).center α).1 m α i p.1 p.2 γ‖ ≤ W1 w * W1 w' * F α.1 * (Ab Cs c.ν δ₀ R₀ γ * Se Cs c.ν δ₀ R₀ (J/m) γ) := by
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => (Finset.mem_erase.1 hp).1 (Prod.ext h1 h2)
      exact (Vz_le h₂ hr h8 he hγ (fun s => all w i.1.2 p.1 s) (fun s => hS w' i.2.2 i.2.2.isLt s p.2 h2)).trans (le_of_eq (by ring))
    · exact (Vz_le h₂ hr h8 he hγ (fun s => hS w i.1.2 i.1.2.isLt s p.1 h1) (fun s => all w' i.2.2 p.2 s)).trans (le_of_eq (by ring))
  unfold Rs
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ one).trans ?_)
  rw [nsmul_eq_mul]
  have cd : (((Finset.univ : Finset (Fin 3 × Fin 3)).erase (0,0)).card : ℝ) ≤ 9 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp; norm_num
  exact (mul_le_mul_of_nonneg_right cd T0).trans (le_of_eq (by ring))

include hD h hm hloc h9 hν hδ hC hr h8 in
/-- **the representation at one history** -/
theorem V_rep {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (he : Ev b ε hor d J (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2))))
    {γ : HB d J} (hγ : γ ∈ Tz d J) {K : ℝ} (hK : 1 ≤ K) (α : Lab' b ε P hor d J c R₀ N) (i : VV d J) :
    PairRep (fun s t => column 𝐐 f ((book F hF).center α).1 i.1 s t γ) (fun s t => column 𝐐 f ((book F hF).center α).1 i.2 s t γ)
      (V1 h₂ F hF f m α i γ) (K * (book F hF).mass α) := by
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  have bd (j : J86.Cell d J) : Bounds (fun s t => column 𝐐 f ((book F hF).center α).1 j s t γ)
      (W1 (fun e => f e j.1 - f e ((book F hF).center α).1) * Ab Cs c.ν δ₀ R₀ γ) := fun s t h0 h1 h2 =>
    X_le (FH.W14.coupA b ε hor d h₂) h₂ _ j.2 s t γ fun e => inc_le (FH.W14.coupA b ε hor d h₂) h₂ hD h hm hloc h9 hν hδ hC hγ e j.2.isLt h0 h1 h2
  have F0 := hF α.1
  refine FH.I6.rep_of_controls (bd i.1) (bd i.2) (mul_nonneg (zero_le_one.trans hK) F0) fun B C hB hC' => ?_
  have p0 := mul_nonneg hB.nonneg hC'.nonneg
  have v : ‖V1 h₂ F hF f m α i γ‖ ≤ B * C * F α.1 := Vz_le h₂ hr h8 he hγ
    (fun s I hI => grid_sum hJ hm0 hd s i.1.2.isLt 0 (X_inc (FH.W14.coupA b ε hor d h₂) h₂ _ i.1.2 γ) hB I hI)
    (fun s I hI => grid_sum hJ hm0 hd s i.2.2.isLt 0 (X_inc (FH.W14.coupA b ε hor d h₂) h₂ _ i.2.2 γ) hC' I hI)
  refine v.trans ?_
  change _ ≤ K * F α.1 * (B * C)
  nlinarith [mul_nonneg p0 F0]
end point

/-! ### measurability -/
theorem Vz_meas (hD : D.Good) (hsm : AllMeasT b ε P hor d J c R₀ N) {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m)
    (hs : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v), AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
      (Readout.sample u hu) (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2))) N).val α γ ∅ v) (Interface.law b ε P hor d J c R₀ N))
    (f : Link d → HI.Site d → ℝ) (x0 : HI.Site d) (α : Lab' b ε P hor d J c R₀ N) (i : VV d J) (z z' : Fin 3) :
    AEStronglyMeasurable (fun γ => Vz b ε P hor c R₀ N h₂ f x0 m α i z z' γ) (Interface.law b ε P hor d J c R₀ N) := by
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  have g (s : Bool) (j : J86.Cell d J) (z : Fin 3) (k : Fin (m^2)) :
      AEStronglyMeasurable (fun γ : HB d J => gz J m s j.2 z (Cw b ε P hor c R₀ N h₂ f x0 j.1 j.2 γ) k) (Interface.law b ε P hor d J c R₀ N) := by
    unfold gz
    split_ifs with hk
    · have q := (part_loc hJ hm0 hd s j.2 z k hk).1
      exact FH.W14.Meas.X_meas (FH.W14.coupA b ε hor d h₂) h₂ hD hsm _ j.2 q (q.trans (loc_mono (J := J) (m := m) j.2 (Nat.le_succ _)))
    · exact aestronglyMeasurable_const
  unfold Vz avB
  simp only [div_eq_mul_inv]
  refine AEStronglyMeasurable.mul_const ?_ _
  refine Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ => AEStronglyMeasurable.neg ?_
  unfold S
  exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
    (Complex.continuous_ofReal.comp_aestronglyMeasurable (g s i.1 z k)).mul
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable (g s' i.2 z' l)).mul (hs _ _ _ _))

set_option maxHeartbeats 1000000 in
/-- **`Item1`** from the inputs at one torus -/
theorem item1_of [Countable (Lab' b ε P hor d J c R₀ N)]
    (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a) (hD : D.Good)
    (h : EarlierT b ε P hor d J c R₀ A N) (hsup : FH.K8.Supply b ε P hor d J c R₀ N)
    {Cs δ₀ : ℝ} (h9 : H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀) (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
    (hτ : 0 ≤ P.τ) (hden : DenLoc b ε P hor d J c R₀ N) (hr : Relates 8 b ε P hor d J c R₀ N) (h8 : LDom b ε P hor d J c R₀ N 8 F)
    (hz : ∀ m, ZZ b ε P hor J c R₀ N h₂ m)
    (hev : ∀ m : ℕ, Ev b ε hor d J (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2))))
    (hT : V84KF.TameT b ε P hor d J c R₀ N (noRead J) (cutO d ρ3 (bin J (1^2))) (cutV b ε hor d τ3 (bin J (1^2))))
    (hs : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v), AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
      (Readout.sample u hu) (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2))) N).val α γ ∅ v) (Interface.law b ε P hor d J c R₀ N))
    (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    (hI : ∀ m s s' e e' k l, Integrable (I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o (fun e => (0,e)) m s s' e e' k l 1) (Interface.law b ε P hor d J c R₀ N))
    (cs : J86D.Join.Costs) (hc : 1 ≤ cs.primitive) :
    Item1 (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) (FH.W14.coupA b ε hor d h₂) h₂ (book F hF) f o cs (fun e => (0,e)) ρ3 τ3 := by
  intro g hg
  have hloc : LocT b ε hor d (FH.W14.coupA b ε hor d h₂) h₂ P J c R₀ N := hsup.loc _ h₂ (FH.W14.coupA_local b ε hor d h₂)
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  let 𝓁 := Interface.law b ε P hor d J c R₀ N
  have hTz : ∀ᵐ γ ∂𝓁, γ ∈ Tz d J := RQ.law_ae b ε P hor d J c R₀ N
  let R (m : ℕ) (γ : HB d J) : ℂ := ∑ α : Lab' b ε P hor d J c R₀ N, ∑ i, Rs h₂ F hF f m α i γ
  let V (m : ℕ) (γ : HB d J) : ℂ := ∑ α : Lab' b ε P hor d J c R₀ N, ∑ i, V1 h₂ F hF f m α i γ
  let W := Mt F hF f
  have W0 : 0 ≤ W := Mt_nn F hF f
  let v := |HR.varpi Cs (1/2) c.ν δ₀ R₀ (1/2)|
  have v0 : 0 ≤ v := abs_nonneg _
  let K : ℝ := W * ((2 + 2 * v) * 2)
  have Rm (m : ℕ) (hm0 : 0 < m) (hd : J ∣ m) : AEStronglyMeasurable (R m) 𝓁 :=
    Finset.aestronglyMeasurable_fun_sum _ fun α _ => Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun p _ => Vz_meas h₂ hD hsup.meas hm0 hd (hs m) f _ α i _ _
  have pe := part_edge (FH.W14.coupA b ε hor d h₂) h₂ hD h hsup.mom hloc h9 hν hδ hC
  have Rb : ∀ᶠ m : ℕ in atTop, J ∣ m → ∀ γ ∈ Tz d J, ‖R m γ‖ ≤ W * (Ab Cs c.ν δ₀ R₀ γ * Se Cs c.ν δ₀ R₀ (J/m) γ) := by
    filter_upwards [pe, eventually_gt_atTop 0] with m h1 hm0 hd γ hγ
    exact rest_le h₂ F hF f hD h hsup.mom hloc h9 hν hδ hC hr h8 hm0 hd (hev m) hγ (h1 hd γ hγ)
  have dom : Integrable (fun γ : HB d J => K * (1 * (1 + nE γ.1))^4) 𝓁 := law_four hT hD h₂ hτ hsup.zeff K 1
  have Rd : ∀ᶠ m : ℕ in atTop, J ∣ m → ∀ᵐ γ ∂𝓁, ‖R m γ‖ ≤ K * (1 * (1 + nE γ.1))^4 := by
    filter_upwards [Rb, Se_dom (d := d) (J := J) (R := R₀) hν hδ hC] with m h1 h2 hd
    filter_upwards [hTz] with γ hγ
    refine (h1 hd γ hγ).trans ?_
    have n0 : (0:ℝ) ≤ nE γ.1 := Nat.cast_nonneg _
    have a1 : Ab Cs c.ν δ₀ R₀ γ ≤ (2 + 2 * v) * (1 + nE γ.1) := by
      change 2 * (nE γ.1 : ℝ) + 2 * v ≤ _
      nlinarith [mul_nonneg v0 n0]
    have a2 : Se Cs c.ν δ₀ R₀ (J/m) γ ≤ 2 * (1 + nE γ.1) := (h2 γ).trans (by linarith)
    have a3 : ((1 + nE γ.1 : ℝ))^2 ≤ (1 + nE γ.1)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have a4 := mul_le_mul a1 a2 (Se_nn ..) (by positivity : (0:ℝ) ≤ (2 + 2 * v) * (1 + nE γ.1))
    have a5 : (2 + 2 * v) * (1 + nE γ.1) * (2 * (1 + nE γ.1)) ≤ ((2 + 2 * v) * 2) * (1 + (nE γ.1 : ℝ))^4 := by
      have := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ (2 + 2 * v) * 2)
      linarith [this, (by ring : (2 + 2 * v) * (1 + (nE γ.1 : ℝ)) * (2 * (1 + nE γ.1)) = ((2 + 2 * v) * 2) * (1 + (nE γ.1 : ℝ))^2)]
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left (a4.trans a5) W0).trans (le_of_eq (by simp only [K]; ring))
  have small : ∀ᶠ m : ℕ in atTop, J ∣ m → ‖∫ γ, R m γ ∂𝓁‖ < g := by
    refine I1.dct J dom ((eventually_gt_atTop 0).mono fun m hm0 hd => Rm m hm0 hd) Rd ?_ hg
    filter_upwards [hTz, Se_zero (b := b) (ε := ε) (P := P) (hor := hor) (d := d) (J := J) (c := c) (R₀ := R₀) (N := N) (R := R₀) hν hδ hC] with γ hγ hz0
    intro r hr0
    have lim : Tendsto (fun m : ℕ => W * (Ab Cs c.ν δ₀ R₀ γ * Se Cs c.ν δ₀ R₀ (J/m) γ)) atTop (𝓝 0) := by
      simpa using (hz0.const_mul (Ab Cs c.ν δ₀ R₀ γ)).const_mul W
    filter_upwards [Rb, lim.eventually (gt_mem_nhds hr0)] with m h1 h2 hd
    exact (h1 hd γ hγ).trans_lt h2
  filter_upwards [small, Rd, eventually_gt_atTop 0] with m hsm hRd hm0 hd
  have iR : Integrable (R m) 𝓁 := dom.mono' (Rm m hm0 hd) (hRd hd)
  have h1 (s s' : Bool) : Integrable (fun γ => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o (fun e => (0,e)) m s s' e e' k l 1 γ) 𝓁 :=
    integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hI m s s' e e' k l
  have h2 (s s' : Bool) : ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), ∫ γ, I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o (fun e => (0,e)) m s s' e e' k l 1 γ
      ∂Interface.law b ε P hor d J c R₀ N = ∫ γ, ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o (fun e => (0,e)) m s s' e e' k l 1 γ
      ∂Interface.law b ε P hor d J c R₀ N := by
    rw [integral_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum _ fun l _ => hI m s s' e e' k l]
  have iT : Integrable (fun γ => avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o (fun e => (0,e)) m s s' e e' k l 1 γ) 𝓁 := by
    unfold avB
    exact (integrable_finset_sum _ fun s _ => integrable_finset_sum _ fun s' _ => h1 s s').div_const _
  have eq : (fun γ => avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o (fun e => (0,e)) m s s' e e' k l 1 γ)
      =ᵐ[𝓁] fun γ => V m γ + R m γ := by
    filter_upwards [hTz] with γ hγ
    exact total h₂ F hF f hD h hsup.mom hloc h9 hν hδ hC o hm0 hd hγ (hz m)
  have iV : Integrable (V m) 𝓁 := by
    refine (iT.sub iR).congr ?_
    filter_upwards [eq] with γ hγ
    rw [Pi.sub_apply, hγ, add_sub_cancel_right]
  refine ⟨(∫ γ, V m γ ∂𝓁).re,⟨V1 h₂ F hF f m, fun α i _ => ⟨Vz_meas h₂ hD hsup.meas hm0 hd (hs m) f _ α i 0 0, ?_⟩, ?_⟩, ?_⟩
  · filter_upwards [hTz] with γ hγ
    exact V_rep h₂ F hF f hD h hsup.mom hloc h9 hν hδ hC hr h8 hm0 hd (hev m) hγ hc α i
  · refine congrArg Complex.re (integral_congr_ae ?_)
    filter_upwards [hTz] with γ hγ
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun α _ => ?_
    unfold vvValue
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Vz_loc h₂ hden hF f _ α i hi hγ).symm
  have h3 : T4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o (fun e => (0,e)) m 1 = (∫ γ, V m γ ∂𝓁).re + (∫ γ, R m γ ∂𝓁).re := by
    unfold T4
    simp only [h2]
    rw [avB_int h1, integral_congr_ae eq, integral_add iV iR, Complex.add_re]
  rw [h3]
  have h6 := (Complex.re_le_norm (∫ γ, R m γ ∂𝓁)).trans (hsm hd).le
  linarith

/-- **`Item1` for the actual model**, any bound F with `LDom`; the only demand on the costs is 1 ≤ cs.primitive -/
theorem item1 {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N → ∀ (h₂ : 2 ≤ d) (Cs δ₀ : ℝ), 0 ≤ Cs → 0 ≤ δ₀ →
      H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀ →
      ∀ (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a), LDom b ε P hor d J c R₀ N 8 F →
      ∀ (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (cs : J86D.Join.Costs), 1 ≤ cs.primitive →
      haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
      Item1 (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) (FH.W14.coupA b ε hor d h₂) h₂ (book F hF) f o cs
        (fun e => (0,e)) (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) := by
  obtain ⟨R₁,h1,H1⟩ := RQ.keepT hD c hc A 8 hA
  obtain ⟨R₂,h2,H2⟩ := V84K.denLoc hD c hc A hA
  obtain ⟨R₃,h3,H3⟩ := V84K.zeroT hD c hc A 8 hA
  obtain ⟨R₄,h4',H4⟩ := FH.K8.supply hD c hc A hA
  obtain ⟨R₅,h5,H5⟩ := I1.relates hD c hc A 8 hA
  refine ⟨max (max R₁ R₄) (max R₂ (max R₃ R₅)),(h1.trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF h8 f o cs hcs
  simp only [max_le_iff] at hR
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  obtain ⟨h,HK⟩ := H1 R₀ hR.1.1
  have S := H4 R₀ hR.1.2 ε b P hor d J e0 hσ hτ hd h4 N hN he
  have p0 := FH.W17.probes3_none (J := J) (b := b) (ε := ε) (hor := hor) hD h₂
  have card : max (8:ℝ) (Fintype.card Bool) ≤ 8 := by simp; norm_num
  have hp (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) : Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J (m^2))) 8 :=
    RQ.probes_up card (FH.W13.Phys.cut_probes p0 (bins (J := J) (m^2)).meas (bins (J := J) (m^2)).disj u hu)
  have hev (m : ℕ) : Interface.Probes b ε hor d J (noRead J)
      (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J (m^2))) 8 := by
    have q := hp m (fun _ => 0) (fun _ => ⟨le_rfl, Nat.cast_nonneg _⟩)
    exact ⟨q.one, fun k I a _ _ => by simp [noRead], fun f _ _ t => t.elim, q.ord, q.ordm, q.vert, q.vertm⟩
  have hev' (m : ℕ) : Ev b ε hor d J (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J (m^2))) :=
    ⟨(hev m).one, fun k I a _ _ => by simp, fun f _ _ t => t.elim, (hev m).ord, (hev m).ordm, (hev m).vert, (hev m).vertm⟩
  have k (m u hu) := HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (hp m u hu) N hN he
  refine item1_of h₂ F hF hD he S h9 hc.n.1 hδ hC hτ (H2 R₀ hR.2.1 ε b P hor d J e0 hσ hd h4 N hN he)
    (H5 R₀ hR.2.2.2 ε b P hor d J e0 hσ hd h4 N hN he) h8
    (fun m s s' k' l => H3 R₀ hR.2.2.1 ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (hp m _ _) N hN he) hev'
    (FH.V84KF.tameT_of (HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (hev 1) N hN he))
    (fun m u hu α v => ?_) f o (fun m s s' e e' k' l => ?_) cs hcs
  · refine ((RQ.measuredO (k m u hu) α v).aestronglyMeasurable).congr ?_
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    exact congrFun (RQ.cutJ_in hγ) v
  · have o' := k m _ (u4_mem J m s s' k' l)
    exact FH.V84KF.item_intT hD h₂ (FH.V84KF.tameT_of o') hτ
      (FH.W13.Phys.effI_exp (RQ.eff_intT ⟨_,hp m _ (u4_mem J m s s' k' l)⟩ hτ o')) (RQ.law_okT hτ o').1
      (hp m _ (u4_mem J m s s' k' l)).ordm (hp m _ (u4_mem J m s s' k' l)).ord (by norm_num) _ _ _ 1

/-! ### the call sites -/
section wire
open FH.V84KW
variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool}

/-- **item 1 at the call sites** -/
theorem s1 (hD : D.Good) : NeedAt rk b cst hor (S1 (D := D)) := by
  refine needAt_ofH (k := fun _ _ => 1) hD fun K hK c hc A hA => ?_
  obtain ⟨R₁,-,H⟩ := item1 hD c hc A hA
  exact ⟨R₁, fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o hg cs hk =>
    H R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o cs hk.2.2.2.1⟩

omit [FHGR.U.Item3] in
/-- the form asked by `needH13_from` -/
theorem s1U (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor S1 :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @s1 (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD⟩
omit [FHGR.U.Item3] in
/-- SAV 3 from SAV 2 for all constants -/
theorem sav3U (hor : Bool) (h : FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor (SAV 2)) :
    FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor (SAV 3) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, fun T D hD cst S K ru => @FH.RQ.sav3_of (FH.R5.item3 T) D FH.RZ.RK (FH.RZ.bs hD) cst hor (hk T D hD cst S K ru)⟩
end wire
end FH.RQ.VV
#print axioms FH.RQ.VV.total
#print axioms FH.RQ.VV.item1_of
#print axioms FH.RQ.VV.item1
#print axioms FH.RQ.VV.s1
#print axioms FH.RQ.VV.s1U
#print axioms FH.RQ.VV.sav3U
