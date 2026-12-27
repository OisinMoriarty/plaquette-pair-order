/-
I7_Rep. The block u{0,1,2} of (H22) (term 7 of H.13) with one more factor G, which depends on the second bond, sign and bin:
at every history of T the sum over bins and signs is the sum over the functions of `J86S.aav` with the weights `ww3 G`
(`six_eq`), and ‖ww3 G‖ ≤ F α · B if |G| ≤ B on the bins of the cell (`ww3_le`), whatever the number of bins.
Follows FH/K8_Item10.lean with three slots in place of four.
-/
import FH.K8_Item10
import FH.K9_Clamp
open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.I7
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S FH.V84K FH.Q84.Need
open FH.K8 (dc dc_mem on_lab near_cut shuf5 mul_avB avB_int)
open FH.K9 (Vt)

theorem blk_012 {α : Type} [Fintype α] (p : Fin 4 → α → ℂ) (X : Jet α) :
    V84Z.blk p X {0,1,2} = ∑ a, p 0 a * ∑ b, p 1 b * ∑ c, p 2 c * X ![some a,some b,some c,none] := by
  unfold V84Z.blk
  rw [show (List.finRange 4).filter (· ∈ ({0,1,2} : Finset (Fin 4))) = [0,1,2] by decide]
  change probe (p 0) 0 (probe (p 1) 1 (probe (p 2) 2 X)) vacant = _
  unfold probe
  rw [if_pos (show (vacant : Slot α) 0 = none from rfl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [if_pos (by simp [vacant])]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [if_pos (by simp [vacant])]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  funext i; fin_cases i <;> simp [update, vacant]

theorem group3 {A C X Y : Type} [Fintype A] [Fintype C] [Fintype X] [Fintype Y] (g : A → A → C → ℂ) (p q : X) (r : Y) :
    ∑ i : A × X, ∑ j : A × X, ∑ y : C × Y, (if p = i.2 ∧ q = j.2 ∧ r = y.2 then g i.1 j.1 y.1 else 0) = ∑ a, ∑ a', ∑ x, g a a' x := by
  simp only [Fintype.sum_prod_type, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_irrel]

theorem shuf3 {A C K : Type} [Fintype A] [Fintype C] [Fintype K] (g : K → K → A → A → C → ℂ) :
    ∑ k, ∑ l, ∑ i, ∑ j, ∑ y, g k l i j y = ∑ i, ∑ j, ∑ y, ∑ k, ∑ l, g k l i j y := by
  have h := Fintype.sum_equiv (⟨fun p => (p.2.2.1,p.2.2.2.1,p.2.2.2.2,p.1,p.2.1),
    fun p => (p.2.2.2.1,p.2.2.2.2,p.1,p.2.1,p.2.2.1),
    fun _ => rfl,fun _ => rfl⟩ : K × K × A × A × C ≃ A × A × C × K × K)
    (fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun p => g p.2.2.2.1 p.2.2.2.2 p.1 p.2.1 p.2.2.1) fun _ => rfl
  simpa only [Fintype.sum_prod_type] using h

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E]

/-- two bins, two bonds, one site -/
def sl3 {M : ℕ} (a : Link d → E) (k l : Fin M) (e e' : Link d) (x : HI.Site d) : Slot (Coord Bool (Pl d) (Fin M × E)) :=
  ![some (.inr (k,a e)),some (.inl (false,vP d x)),some (.inr (l,a e')),none]

variable (b ε P hor c R₀ N) in
/-- the coefficient of one function -/
def v3 (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (a : Link d → E) (m : ℕ) (s s' : Bool) (k l : Fin (m^2))
    (α : Lab' b ε P hor d J c R₀ N) (e e' : Link d) (x : HI.Site d) (γ : HB d J) : ℂ :=
  (Interface.potN b ε P hor d J c R₀ (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2)))
    (cutV b ε hor d τ (bin J (m^2))) N).val α.1 γ ∅ (sl3 a k l e e' x)

/-- the bins and the sign which belong to three labels -/
def Fit3 (J : ℕ) [NeZero J] (m : ℕ) (s : Bool) (k l : Fin (m^2)) (i j : Link d × Fin J) (y : J86.Cell d J) : Prop :=
  dc J (lft J (m^2) k) = i.2 ∧ dc J (lft J (m^2) l) = j.2 ∧ dc J (FH.V84S.pt J m 1 s k) = y.2

variable (b ε P hor c R₀ N) in
/-- **the weights**, with the factor G(second bond, its sign, its bin) -/
def ww3 (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (a : Link d → E) (m : ℕ) (G : Link d → Bool → Fin (m^2) → ℂ)
    (α : Lab' b ε P hor d J c R₀ N) (γ : HB d J) (i j : Link d × Fin J) (y : J86.Cell d J) : ℂ :=
  avB fun s s' => ∑ k, ∑ l, if Fit3 J m s k l i j y then v3 b ε P hor c R₀ N ρ τ a m s s' k l α i.1 j.1 y.1 γ * G j.1 s' l else 0

variable {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {a : Link d → E}

/-- the joining term 6: the coefficients of all functions times the row R' at its time -/
theorem i4_six [Fintype (Lab' b ε P hor d J c R₀ N)] (hD : D.Good) (h₂ : 2 ≤ d) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (s s' : Bool)
    (e e' : Link d) (k l : Fin (m^2)) (γ : HB d J) :
    I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 6 γ =
      (∑ α : Lab' b ε P hor d J c R₀ N, ∑ x, (f e x : ℂ) * v3 b ε P hor c R₀ N ρ τ a m s s' k l α e e' x γ) *
        (Vt b ε P hor J c R₀ N (f e') (FH.V84S.pt J m 1 s' l) γ - o e') := by
  have um := u4_mem J m s s' k l
  have r3 := FH.K9.read_Vc (b := b) (ε := ε) (P := P) (c := c) (R₀ := R₀) (N := N) (ρ := cutO d ρ (bin J (m^2)))
    (τ := cutV b ε hor d τ (bin J (m^2))) hD h₂ um true (f e') 3 (p4 (d := d) (f e) (f e') (a e) (a e') k l) rfl γ
  change V84Z.blk (p4 (d := d) (f e) (f e') (a e) (a e') k l) _ {0,1,2} * (_ + _ + -(o e' : ℂ)) = _
  have v3' : Vt b ε P hor J c R₀ N (f e') (FH.V84S.pt J m 1 s' l) γ = FH.K9.Vc b ε P hor c R₀ N (f e') (u4 J m s s' k l true) (um true) γ :=
    FH.K9.Vt_in _ (um true) γ
  rw [r3, ← sub_eq_add_neg, v3']
  congr 1
  rw [blk_012]
  have rs (g : HI.Site d → ℝ) (t : Bool) (G : Coord Bool (Pl d) (Fin (m^2) × E) → ℂ) :
      ∑ z, V84Z.row g t z * G z = ∑ x, (g x : ℂ) * G (.inl (t,vP d x)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [V84Z.row, zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
    rw [Finset.sum_eq_single t (fun t'' _ h => by simp [h]) (by simp), ← Equiv.sum_comp (vP d)]
    simp
  have es (k : Fin (m^2)) (i : E) (G : Coord Bool (Pl d) (Fin (m^2) × E) → ℂ) : ∑ z, ptest k i z * G z = G (.inr (k,i)) := by
    rw [Fintype.sum_sum_type]
    simp [ptest]
  change ∑ z, ptest k (a e) z * ∑ z1, V84Z.row (f e) false z1 * ∑ z2, ptest l (a e') z2 * _ = _
  rw [es, rs]
  simp only [es, on_lab]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

section one
variable {q : Couplings b ε hor d}
variable (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a)

/-- the coefficient vanishes unless all three labels lie in the support -/
theorem v3_zero (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ)))
    (hq : FH.W13.Repairs.LocalC q) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) (hden : DenLoc b ε P hor d J c R₀ N)
    {m : ℕ} (hm : 0 < m) (hd : J ∣ m) {s s' : Bool} {k l : Fin (m^2)} (α : Lab' b ε P hor d J c R₀ N)
    {i j : Link d × Fin J} {y : J86.Cell d J} (hf : Fit3 J m s k l i j y) {γ : HB d J} (hγ : γ ∈ Tz d J)
    (h : ¬ (i ∈ J86S.legs (book F hF) α ∧ j ∈ J86S.legs (book F hF) α ∧ y ∈ (book F hF).X α)) :
    v3 b ε P hor c R₀ N ρ τ a m s s' k l α i.1 j.1 y.1 γ = 0 := by
  obtain ⟨i,ki⟩ := i
  obtain ⟨j,kj⟩ := j
  obtain ⟨x,kx⟩ := y
  obtain ⟨h1,h2,h3⟩ := hf
  dsimp only at h1 h2 h3
  have M0 : 0 < m^2 := by positivity
  have dM : J ∣ m^2 := dvd_pow hd two_ne_zero
  have um := u4_mem J m s s' k l
  by_contra hne
  refine h ⟨(J86S.mem_legs _).2 (cl_units ?_),(J86S.mem_legs _).2 (cl_units ?_),cl_units ?_⟩
  · by_contra hc
    rw [← h1] at hc
    exact hne (hev _ _ _ _ _ _ (near_cut ao av hq M0 dM k i) α.1 hc γ hγ ∅ _ ⟨0,rfl⟩)
  · by_contra hc
    rw [← h2] at hc
    exact hne (hev _ _ _ _ _ _ (near_cut ao av hq M0 dM l j) α.1 hc γ hγ ∅ _ ⟨2,rfl⟩)
  · by_contra hc
    rw [← h3] at hc
    have g := dc_mem (J := J) (um false).1 (um false).2
    exact hne (hden _ um _ _ false (vP d x) _ g.1 g.2 α.1 hc γ hγ ∅ _ ⟨1,rfl⟩)

/-- **all bins at once**: for fixed signs the coefficients of one function cost F α, whatever m -/
theorem v3_sum (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ} (hm : 0 < m)
    (hp : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8)
    (s s' : Bool) (α : Lab' b ε P hor d J c R₀ N) (e e' : Link d) (x : HI.Site d) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    ∑ k, ∑ l, ‖v3 b ε P hor c R₀ N ρ τ a m s s' k l α e e' x γ‖ ≤ F α.1 := by
  haveI : Nonempty (Fin (m^2)) := ⟨⟨0,by positivity⟩⟩
  let K := Fin (m^2) × Fin (m^2)
  let R : Readout J (K × Bool) := Readout.sample (fun q => u4 J m s s' q.1.1 q.1.2 q.2) fun q => u4_mem J m s s' q.1.1 q.1.2 q.2
  have hL : FH.W13.L.Phys.LProbes b ε hor d J R (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8 :=
    ⟨by norm_num,fun u => hp _ (u4_mem J m s s' u.1 u.2)⟩
  have key := h8.1 R _ _ hL α.1 γ hγ ∅
  set A := (Interface.potN b ε P hor d J c R₀ R (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val α.1 γ ∅ with hA
  let df : K := Classical.arbitrary _
  let bn : Pat (Fin (m^2) × E) → K := fun p => match p 0, p 2 with
    | some (some z), some (some z') => (z.1,z'.1)
    | _, _ => df
  have ex := FH.W13.extract (K := K) A id (fun u v => v = sl3 a u.1 u.2 e e' x) bn (by
    rintro u v rfl; rfl)
  refine le_trans (le_of_eq ?_) (ex.trans key)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  have hs : FH.V84R.Sub (b := b) (ε := ε) (hor := hor) (d := d) (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l))
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) R (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))
      (fun t => ((k,l),t)) id := ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  have r := FH.V84R.re_pot (P := P) (c := c) (R₀ := R₀) hs N α.1 γ ∅ (sl3 a k l e e' x)
  refine congrArg norm (r.symm.trans ?_)
  change A _ = A _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem ww3_le (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ} (hm : 0 < m)
    (hp : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8)
    {G : Link d → Bool → Fin (m^2) → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (α : Lab' b ε P hor d J c R₀ N) (i j) (y) {γ : HB d J} (hγ : γ ∈ Tz d J)
    (hG : ∀ s' (l : Fin (m^2)), dc J (lft J (m^2) l) = j.2 → ‖G j.1 s' l‖ ≤ B) :
    ‖ww3 b ε P hor c R₀ N ρ τ a m G α γ i j y‖ ≤ F α.1 * B := by
  refine avB_norm fun s s' => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (v3_sum (a := a) F h8 hm hp s s' α i.1 j.1 y.1 hγ) hB)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs with h
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hG s' l h.2.1) (norm_nonneg _)
  · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) hB

/-- **the identity at one history**, for any factor G -/
theorem six_eq [Fintype (Lab' b ε P hor d J c R₀ N)]
    (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ)))
    (hq : FH.W13.Repairs.LocalC q) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) (hden : DenLoc b ε P hor d J c R₀ N)
    {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (f : Link d → HI.Site d → ℝ) (G : Link d → Bool → Fin (m^2) → ℂ) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    (avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2),
      (∑ α : Lab' b ε P hor d J c R₀ N, ∑ x, (f e x : ℂ) * v3 b ε P hor c R₀ N ρ τ a m s s' k l α e e' x γ) * G e' s' l) =
      ∑ α : Lab' b ε P hor d J c R₀ N, J86S.aav (book F hF) α f (ww3 b ε P hor c R₀ N ρ τ a m G α γ) := by
  have z (α : Lab' b ε P hor d J c R₀ N) (i j y)
      (h : ¬ (i ∈ J86S.legs (book F hF) α ∧ j ∈ J86S.legs (book F hF) α ∧ y ∈ (book F hF).X α)) :
      ww3 b ε P hor c R₀ N ρ τ a m G α γ i j y = 0 := by
    unfold ww3 avB
    rw [Finset.sum_eq_zero, zero_div]
    intro s _
    refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hf
    · rw [v3_zero F hF ao av hq hev hden hm hd α hf hγ h, zero_mul]
    · rfl
  have full (α : Lab' b ε P hor d J c R₀ N) : J86S.aav (book F hF) α f (ww3 b ε P hor c R₀ N ρ τ a m G α γ) =
      ∑ i : Link d × Fin J, ∑ j : Link d × Fin J, ∑ y : J86.Cell d J, (f i.1 y.1 : ℂ) * ww3 b ε P hor c R₀ N ρ τ a m G α γ i j y := by
    unfold J86S.aav
    rw [Finset.sum_comm (s := Finset.univ)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).trans (Finset.sum_congr rfl fun j _ =>
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans (Finset.sum_congr rfl fun i _ =>
      Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_))
    · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun y _ => by rw [z α i j y fun h => hj h.2.1, mul_zero]
    · exact Finset.sum_eq_zero fun y _ => by rw [z α i j y fun h => hi h.1, mul_zero]
    · rw [z α i j y fun h => hy h.2.2, mul_zero]
  have one (α : Lab' b ε P hor d J c R₀ N) :
      ∑ i : Link d × Fin J, ∑ j : Link d × Fin J, ∑ y : J86.Cell d J, (f i.1 y.1 : ℂ) * ww3 b ε P hor c R₀ N ρ τ a m G α γ i j y =
      avB fun s s' => ∑ k : Fin (m^2), ∑ l : Fin (m^2), ∑ e, ∑ e', ∑ x, (f e x : ℂ) * (v3 b ε P hor c R₀ N ρ τ a m s s' k l α e e' x γ * G e' s' l) := by
    have e1 (s s' : Bool) : ∑ k : Fin (m^2), ∑ l : Fin (m^2), ∑ e, ∑ e', ∑ x, (f e x : ℂ) * (v3 b ε P hor c R₀ N ρ τ a m s s' k l α e e' x γ * G e' s' l) =
        ∑ i : Link d × Fin J, ∑ j : Link d × Fin J, ∑ y : J86.Cell d J, ∑ k : Fin (m^2), ∑ l : Fin (m^2),
          (f i.1 y.1 : ℂ) * if Fit3 J m s k l i j y then v3 b ε P hor c R₀ N ρ τ a m s s' k l α i.1 j.1 y.1 γ * G j.1 s' l else 0 := by
      refine Eq.trans ?_ (shuf3 _)
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [← group3 (X := Fin J) (Y := Fin J) (fun e e' x => (f e x : ℂ) * (v3 b ε P hor c R₀ N ρ τ a m s s' k l α e e' x γ * G e' s' l))
        (dc J (lft J (m^2) k)) (dc J (lft J (m^2) l)) (dc J (FH.V84S.pt J m 1 s k))]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
      unfold Fit3
      split_ifs <;> simp
    simp only [e1, ww3, mul_avB, avB_sum, Finset.mul_sum]
  simp only [full, one]
  rw [← avB_sum]
  congr 1
  funext s s'
  refine Eq.trans ?_ (shuf5 _)
  simp only [Finset.sum_mul, mul_assoc]
end one
end FH.I7
#print axioms FH.I7.i4_six
#print axioms FH.I7.ww3_le
#print axioms FH.I7.six_eq
