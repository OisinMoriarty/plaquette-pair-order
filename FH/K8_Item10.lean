/-
K8_Item10. `V84K.Item10`: the connected block u{0,1,2,3} of (H22), term 11 of H.13. At every m > 0 with J | m
the term T4 m 10 EQUALS the mean of `J86S.aavv` with explicit weights `ww`: no error γ is used. For one function α the bins
and signs are grouped by the unit cell of the bin (event legs) and by a unit cell which holds the actual sample time (density
legs). The bound |ww| ≤ B.mass α does not see the number of bins (`V84K.LDom`, `W13.extract`); 1 ≤ cs.linked suffices.
-/
import FH.V84K_Items
import FH.K9_EvLoc
import FH.K8_Local
import FH.W17_Use
open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K8
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S FH.V84K FH.Q84.Need

/-! ### cells -/
section cells
variable (J : ℕ) [NeZero J]
/-- a unit cell of the time u -/
def dc (u : ℝ) : Fin J := ⟨min ⌊u⌋₊ (J-1), by have := Nat.pos_of_ne_zero (NeZero.ne J); omega⟩

variable {J}
theorem dc_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ J) : ((dc J u : Fin J) : ℝ) ≤ u ∧ u ≤ ((dc J u : Fin J) : ℝ) + 1 := by
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  have hf := Nat.floor_le h0
  have hf' := (Nat.lt_floor_add_one u).le
  change ((min ⌊u⌋₊ (J-1) : ℕ) : ℝ) ≤ u ∧ u ≤ ((min ⌊u⌋₊ (J-1) : ℕ) : ℝ) + 1
  rcases le_total ⌊u⌋₊ (J-1) with h | h
  · rw [min_eq_left h]; exact ⟨hf,hf'⟩
  · rw [min_eq_right h]
    have e : ((J-1 : ℕ) : ℝ) + 1 = J := by exact_mod_cast Nat.sub_add_cancel hJ
    exact ⟨(Nat.cast_le.2 h).trans hf,by rw [e]; exact h1⟩

/-- if J | M, a bin lies in one unit cell -/
theorem bin_cell {M : ℕ} (hM : 0 < M) (hd : J ∣ M) (k : Fin M) {x : ℝ} (hx : x ∈ bin J M k) :
    ((dc J (lft J M k) : Fin J) : ℝ) < x ∧ x ≤ ((dc J (lft J M k) : Fin J) : ℝ) + 1 := by
  obtain ⟨n,rfl⟩ := hd
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  have hn : 0 < n := Nat.pos_of_mul_pos_left hM
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have e : lft J (J*n) k = (k:ℝ) / n := by unfold lft; push_cast; field_simp
  obtain ⟨a,b⟩ := lft_near J0 hM hx.1.1
  rw [hx.2, e] at a b
  have e2 : (J:ℝ) / ((J*n : ℕ):ℝ) = 1/n := by push_cast; field_simp
  rw [e2] at b
  have l0 : (0:ℝ) ≤ (k:ℝ)/n := by positivity
  have lt : (k:ℝ)/n < J := by
    rw [div_lt_iff₀ n0]; exact_mod_cast k.isLt
  rw [e]
  refine ⟨(dc_mem l0 lt.le).1.trans_lt a,b.trans ?_⟩
  have fl : ⌊(k:ℝ)/n⌋₊ ≤ J-1 := by
    have := (Nat.floor_lt l0).2 lt; omega
  have v : ((dc J ((k:ℝ)/n) : Fin J) : ℕ) = ⌊(k:ℝ)/n⌋₊ := min_eq_left fl
  have s := Nat.lt_floor_add_one ((k:ℝ)/n)
  rw [← v, div_lt_iff₀ n0] at s
  have s' : (k:ℕ) + 1 ≤ (((dc J ((k:ℝ)/n) : Fin J) : ℕ) + 1) * n := by exact_mod_cast s
  have s'' : ((k:ℕ):ℝ) + 1 ≤ ((((dc J ((k:ℝ)/n) : Fin J) : ℕ) : ℝ) + 1) * n := by exact_mod_cast s'
  rw [← add_div, div_le_iff₀ n0]
  exact s''
end cells

/-! ### four slots, sums -/
theorem blk_four {α : Type} [Fintype α] (p : Fin 4 → α → ℂ) (X : Jet α) :
    V84Z.blk p X {0,1,2,3} = ∑ a, p 0 a * ∑ b, p 1 b * ∑ c, p 2 c * ∑ e, p 3 e * X ![some a,some b,some c,some e] := by
  unfold V84Z.blk
  rw [show (List.finRange 4).filter (· ∈ ({0,1,2,3} : Finset (Fin 4))) = [0,1,2,3] by decide]
  change probe (p 0) 0 (probe (p 1) 1 (probe (p 2) 2 (probe (p 3) 3 X))) vacant = _
  unfold probe
  rw [if_pos (show (vacant : Slot α) 0 = none from rfl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [if_pos (by simp [vacant])]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [if_pos (by simp [vacant])]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [if_pos (by simp [vacant])]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 2
  funext i; fin_cases i <;> simp [update]

/-- grouping of a sum by labels -/
theorem group {A C X Y : Type} [Fintype A] [Fintype C] [Fintype X] [Fintype Y]
    (g : A → A → C → C → ℂ) (p q : X) (r s : Y) :
    ∑ i : A × X, ∑ j : A × X, ∑ y : C × Y, ∑ y' : C × Y,
      (if p = i.2 ∧ q = j.2 ∧ r = y.2 ∧ s = y'.2 then g i.1 j.1 y.1 y'.1 else 0) = ∑ a, ∑ a', ∑ x, ∑ x', g a a' x x' := by
  simp only [Fintype.sum_prod_type, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_irrel]

theorem shuf5 {A K L : Type} [Fintype A] [Fintype K] [Fintype L] (g : A → A → K → K → L → ℂ) :
    ∑ e, ∑ e', ∑ k, ∑ l, ∑ x, g e e' k l x = ∑ x, ∑ k, ∑ l, ∑ e, ∑ e', g e e' k l x := by
  have h := Fintype.sum_equiv (⟨fun p => (p.2.2.2.2,p.2.2.1,p.2.2.2.1,p.1,p.2.1),fun p => (p.2.2.2.1,p.2.2.2.2,p.2.1,p.2.2.1,p.1),
    fun _ => rfl,fun _ => rfl⟩ : A × A × K × K × L ≃ L × K × K × A × A) (fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun p => g p.2.2.2.1 p.2.2.2.2 p.2.1 p.2.2.1 p.1) fun _ => rfl
  simpa only [Fintype.sum_prod_type] using h

theorem shuf6 {A C K : Type} [Fintype A] [Fintype C] [Fintype K] (g : K → K → A → A → C → C → ℂ) :
    ∑ k, ∑ l, ∑ i, ∑ j, ∑ y, ∑ y', g k l i j y y' = ∑ i, ∑ j, ∑ y, ∑ y', ∑ k, ∑ l, g k l i j y y' := by
  have h := Fintype.sum_equiv (⟨fun p => (p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2,p.1,p.2.1),
    fun p => (p.2.2.2.2.1,p.2.2.2.2.2,p.1,p.2.1,p.2.2.1,p.2.2.2.1),
    fun _ => rfl,fun _ => rfl⟩ : K × K × A × A × C × C ≃ A × A × C × C × K × K)
    (fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (fun p => g p.2.2.2.2.1 p.2.2.2.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1) fun _ => rfl
  simpa only [Fintype.sum_prod_type] using h

theorem mul_avB (z : ℂ) (g : Bool → Bool → ℂ) : z * avB g = avB fun s s' => z * g s s' := by
  unfold avB; simp only [Fintype.sum_bool]; ring

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E]

/-- the potential on the whole torus is the finite sum over its functions -/
theorem on_lab [Fintype (Lab' b ε P hor d J c R₀ N)] {T F : Type} [Fintype T] [Fintype F] (r : Readout J T) (ρ : ℝ → Ac d → F → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → F → ℂ) (γ : HB d J) (v : Slot (Coord T (Pl d) F)) :
    (Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅ v =
      ∑ a : Lab' b ε P hor d J c R₀ N, (Interface.potN b ε P hor d J c R₀ r ρ τ N).val a.1 γ ∅ v := by
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
  set Y := Interface.potN b ε P hor d J c R₀ r ρ τ N with hY
  have e : Y.on Finset.univ γ ∅ v = ∑ a, Y.read Finset.univ γ ∅ a v := tsum_fintype _
  rw [e]
  have e2 (a) : Y.read Finset.univ γ ∅ a v =
      if ((Interface.scalN b ε P hor d J c R₀ N).sup a).Nonempty then Y.val a γ ∅ v else 0 := by
    unfold PotJ.read
    by_cases h : ((Interface.scalN b ε P hor d J c R₀ N).sup a).Nonempty
    · rw [if_pos h, if_neg]
      obtain ⟨w, hw⟩ := h
      exact fun hd => Finset.disjoint_left.1 hd hw (Finset.mem_univ w)
    · rw [if_neg h, if_pos]
      · rfl
      · rw [Finset.not_nonempty_iff_eq_empty.1 h]; exact Finset.disjoint_empty_left _
  simp only [e2]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun a => by simp) fun a => Y.val a γ ∅ v

/-- the slot of two bins, two bonds, two sites -/
def sl4 {M : ℕ} (a : Link d → E) (k l : Fin M) (e e' : Link d) (x x' : HI.Site d) : Slot (Coord Bool (Pl d) (Fin M × E)) :=
  ![some (.inr (k,a e)),some (.inl (false,vP d x)),some (.inr (l,a e')),some (.inl (true,vP d x'))]

variable (b ε P hor c R₀ N) in
/-- the connected coefficient of one function -/
def vv (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (a : Link d → E) (m : ℕ) (s s' : Bool) (k l : Fin (m^2))
    (α : Lab' b ε P hor d J c R₀ N) (e e' : Link d) (x x' : HI.Site d) (γ : HB d J) : ℂ :=
  (Interface.potN b ε P hor d J c R₀ (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2)))
    (cutV b ε hor d τ (bin J (m^2))) N).val α.1 γ ∅ (sl4 a k l e e' x x')

/-- the bins and signs which belong to four labels -/
def Fit (J : ℕ) [NeZero J] (m : ℕ) (s s' : Bool) (k l : Fin (m^2)) (i j : Link d × Fin J) (y y' : J86.Cell d J) : Prop :=
  dc J (lft J (m^2) k) = i.2 ∧ dc J (lft J (m^2) l) = j.2 ∧ dc J (FH.V84S.pt J m 1 s k) = y.2 ∧ dc J (FH.V84S.pt J m 1 s' l) = y'.2

variable (b ε P hor c R₀ N) in
/-- **the weights** -/
def ww (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (a : Link d → E) (m : ℕ)
    (α : Lab' b ε P hor d J c R₀ N) (γ : HB d J) (i j : Link d × Fin J) (y y' : J86.Cell d J) : ℂ :=
  avB fun s s' => ∑ k, ∑ l, if Fit J m s s' k l i j y y' then vv b ε P hor c R₀ N ρ τ a m s s' k l α i.1 j.1 y.1 y'.1 γ else 0

variable {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {a : Link d → E}

/-- the joining term 10 as a sum over the functions -/
theorem i4_ten [Fintype (Lab' b ε P hor d J c R₀ N)] (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (s s' : Bool)
    (e e' : Link d) (k l : Fin (m^2)) (γ : HB d J) :
    I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 10 γ =
      ∑ α : Lab' b ε P hor d J c R₀ N, ∑ x, ∑ x', (f e x : ℂ) * ((f e' x' : ℂ) * vv b ε P hor c R₀ N ρ τ a m s s' k l α e e' x x' γ) := by
  change V84Z.blk (p4 (d := d) (f e) (f e') (a e) (a e') k l) _ {0,1,2,3} = _
  rw [blk_four]
  have rs (g : HI.Site d → ℝ) (t : Bool) (G : Coord Bool (Pl d) (Fin (m^2) × E) → ℂ) :
      ∑ z, V84Z.row g t z * G z = ∑ x, (g x : ℂ) * G (.inl (t,vP d x)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [V84Z.row, zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
    rw [Finset.sum_eq_single t (fun t'' _ h => by simp [h]) (by simp), ← Equiv.sum_comp (vP d)]
    simp
  have es (k : Fin (m^2)) (i : E) (G : Coord Bool (Pl d) (Fin (m^2) × E) → ℂ) : ∑ z, ptest k i z * G z = G (.inr (k,i)) := by
    rw [Fintype.sum_sum_type]
    simp [ptest]
  change ∑ z, ptest k (a e) z * ∑ z1, V84Z.row (f e) false z1 * ∑ z2, ptest l (a e') z2 * ∑ z3, V84Z.row (f e') true z3 * _ = _
  rw [es, rs]
  simp only [es, rs, on_lab]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  rfl

section one
variable {q : Couplings b ε hor d}

/-- the event slot of a bin is near the first site of its bond, in the cell of the bin -/
theorem near_cut (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ)))
    (hq : FH.W13.Repairs.LocalC q) {M : ℕ} (hM : 0 < M) (hd : J ∣ M) (k : Fin M) (e : Link d) :
    FH.K9.Near b ε hor (cutO d ρ (bin J M)) (cutV b ε hor d τ (bin J M)) (k,a e) (vP d e.fst) (dc J (lft J M k)) := by
  constructor
  · intro s x h
    unfold cutO at h
    dsimp only at h
    split_ifs at h with hs
    · have c1 := bin_cell hM hd k hs
      refine ⟨c1.1,c1.2,FH.K9.onLink_site fun h0 => h ?_⟩
      have := q.u_le (.inl x) e
      rw [h0, mul_zero] at this
      rw [ao, abs_nonpos_iff.1 this]; simp
    · exact absurd rfl h
  · intro s v h
    unfold cutV at h
    dsimp only at h
    split_ifs at h with hs
    · have c1 := bin_cell hM hd k hs
      refine ⟨c1.1,c1.2,(hq v e fun h0 => h ?_).1⟩
      rw [av, h0]; simp
    · exact absurd rfl h

variable (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a)

/-- the coefficient vanishes unless all four labels lie in the support -/
theorem vv_zero (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ)))
    (hq : FH.W13.Repairs.LocalC q) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) (hden : DenLoc b ε P hor d J c R₀ N)
    {m : ℕ} (hm : 0 < m) (hd : J ∣ m) {s s' : Bool} {k l : Fin (m^2)} (α : Lab' b ε P hor d J c R₀ N)
    {i j : Link d × Fin J} {y y' : J86.Cell d J} (hf : Fit J m s s' k l i j y y') {γ : HB d J} (hγ : γ ∈ Tz d J)
    (h : ¬ (i ∈ J86S.legs (book F hF) α ∧ j ∈ J86S.legs (book F hF) α ∧ y ∈ (book F hF).X α ∧ y' ∈ (book F hF).X α)) :
    vv b ε P hor c R₀ N ρ τ a m s s' k l α i.1 j.1 y.1 y'.1 γ = 0 := by
  obtain ⟨i,ki⟩ := i
  obtain ⟨j,kj⟩ := j
  obtain ⟨x,kx⟩ := y
  obtain ⟨x',kx'⟩ := y'
  obtain ⟨h1,h2,h3,h4⟩ := hf
  dsimp only at h1 h2 h3 h4
  have M0 : 0 < m^2 := by positivity
  have dM : J ∣ m^2 := dvd_pow hd two_ne_zero
  have um := u4_mem J m s s' k l
  by_contra hne
  refine h ⟨(J86S.mem_legs _).2 (cl_units ?_),(J86S.mem_legs _).2 (cl_units ?_),cl_units ?_,cl_units ?_⟩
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
  · by_contra hc
    rw [← h4] at hc
    have g := dc_mem (J := J) (um true).1 (um true).2
    exact hne (hden _ um _ _ true (vP d x') _ g.1 g.2 α.1 hc γ hγ ∅ _ ⟨3,rfl⟩)

/-- **all bins at once**: for fixed signs the coefficients of one function cost F α, whatever m -/
theorem vv_sum (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ} (hm : 0 < m)
    (hp : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8)
    (s s' : Bool) (α : Lab' b ε P hor d J c R₀ N) (e e' : Link d) (x x' : HI.Site d) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    ∑ k, ∑ l, ‖vv b ε P hor c R₀ N ρ τ a m s s' k l α e e' x x' γ‖ ≤ F α.1 := by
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
  have ex := FH.W13.extract (K := K) A id (fun u v => v = sl4 a u.1 u.2 e e' x x') bn (by
    rintro u v rfl; rfl)
  refine le_trans (le_of_eq ?_) (ex.trans key)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  have hs : FH.V84R.Sub (b := b) (ε := ε) (hor := hor) (d := d) (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l))
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) R (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))
      (fun t => ((k,l),t)) id := ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  have r := FH.V84R.re_pot (P := P) (c := c) (R₀ := R₀) hs N α.1 γ ∅ (sl4 a k l e e' x x')
  refine congrArg norm (r.symm.trans ?_)
  change A _ = A _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem ww_le (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ} (hm : 0 < m)
    (hp : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8)
    (α : Lab' b ε P hor d J c R₀ N) (i j) (y y') {γ : HB d J} (hγ : γ ∈ Tz d J) :
    ‖ww b ε P hor c R₀ N ρ τ a m α γ i j y y'‖ ≤ F α.1 := by
  refine avB_norm fun s s' => ?_
  refine le_trans ?_ (vv_sum (a := a) F h8 hm hp s s' α i.1 j.1 y.1 y'.1 hγ)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

/-- **the identity at one history** -/
theorem ten_eq [Fintype (Lab' b ε P hor d J c R₀ N)]
    (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ)))
    (hq : FH.W13.Repairs.LocalC q) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) (hden : DenLoc b ε P hor d J c R₀ N)
    {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    (avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 10 γ) =
      ∑ α : Lab' b ε P hor d J c R₀ N, J86S.aavv (book F hF) α f (ww b ε P hor c R₀ N ρ τ a m α γ) := by
  have z (α : Lab' b ε P hor d J c R₀ N) (i j y y')
      (h : ¬ (i ∈ J86S.legs (book F hF) α ∧ j ∈ J86S.legs (book F hF) α ∧ y ∈ (book F hF).X α ∧ y' ∈ (book F hF).X α)) :
      ww b ε P hor c R₀ N ρ τ a m α γ i j y y' = 0 := by
    unfold ww avB
    rw [Finset.sum_eq_zero, zero_div]
    intro s _
    refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hf
    · exact vv_zero F hF ao av hq hev hden hm hd α hf hγ h
    · rfl
  have full (α : Lab' b ε P hor d J c R₀ N) : J86S.aavv (book F hF) α f (ww b ε P hor c R₀ N ρ τ a m α γ) =
      ∑ i : Link d × Fin J, ∑ j : Link d × Fin J, ∑ y : J86.Cell d J, ∑ y' : J86.Cell d J,
        (f i.1 y.1 : ℂ) * ((f j.1 y'.1 : ℂ) * ww b ε P hor c R₀ N ρ τ a m α γ i j y y') := by
    unfold J86S.aavv
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans (Finset.sum_congr rfl fun i _ =>
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).trans (Finset.sum_congr rfl fun j _ =>
      (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).trans (Finset.sum_congr rfl fun y _ =>
      Finset.sum_subset (Finset.subset_univ _) fun y' _ hy' => ?_)))
    · exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => by
        rw [z α i j y y' fun h => hi h.1, mul_zero, mul_zero]
    · exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => by
        rw [z α i j y y' fun h => hj h.2.1, mul_zero, mul_zero]
    · exact Finset.sum_eq_zero fun y' _ => by rw [z α i j y y' fun h => hy h.2.2.1, mul_zero, mul_zero]
    · rw [z α i j y y' fun h => hy' h.2.2.2, mul_zero, mul_zero]
  have one (α : Lab' b ε P hor d J c R₀ N) :
      ∑ i : Link d × Fin J, ∑ j : Link d × Fin J, ∑ y : J86.Cell d J, ∑ y' : J86.Cell d J,
        (f i.1 y.1 : ℂ) * ((f j.1 y'.1 : ℂ) * ww b ε P hor c R₀ N ρ τ a m α γ i j y y') =
      avB fun s s' => ∑ k : Fin (m^2), ∑ l : Fin (m^2), ∑ e, ∑ e', ∑ x, ∑ x', (f e x : ℂ) * ((f e' x' : ℂ) * vv b ε P hor c R₀ N ρ τ a m s s' k l α e e' x x' γ) := by
    have e1 (s s' : Bool) : ∑ k : Fin (m^2), ∑ l : Fin (m^2), ∑ e, ∑ e', ∑ x, ∑ x', (f e x : ℂ) * ((f e' x' : ℂ) * vv b ε P hor c R₀ N ρ τ a m s s' k l α e e' x x' γ) =
        ∑ i : Link d × Fin J, ∑ j : Link d × Fin J, ∑ y : J86.Cell d J, ∑ y' : J86.Cell d J, ∑ k : Fin (m^2), ∑ l : Fin (m^2),
          (f i.1 y.1 : ℂ) * ((f j.1 y'.1 : ℂ) * if Fit J m s s' k l i j y y' then vv b ε P hor c R₀ N ρ τ a m s s' k l α i.1 j.1 y.1 y'.1 γ else 0) := by
      refine Eq.trans ?_ (shuf6 _)
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [← group (X := Fin J) (Y := Fin J) (fun e e' x x' => (f e x : ℂ) * ((f e' x' : ℂ) * vv b ε P hor c R₀ N ρ τ a m s s' k l α e e' x x' γ))
        (dc J (lft J (m^2) k)) (dc J (lft J (m^2) l)) (dc J (FH.V84S.pt J m 1 s k)) (dc J (FH.V84S.pt J m 1 s' l))]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      unfold Fit
      split_ifs <;> simp
    simp only [e1, ww, mul_avB, avB_sum, Finset.mul_sum]
  simp only [full, one, i4_ten]
  rw [← avB_sum]
  congr 1
  funext s s'
  exact shuf5 _

/-! ### the item -/
theorem avB_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Bool → Bool → Ω → ℂ} (h : ∀ s s', Integrable (g s s') μ) :
    avB (fun s s' => ∫ ω, g s s' ω ∂μ) = ∫ ω, avB (fun s s' => g s s' ω) ∂μ := by
  unfold avB
  rw [integral_div, integral_finset_sum _ fun s _ => integrable_finset_sum _ fun s' _ => h s s']
  congr 1
  exact Finset.sum_congr rfl fun s _ => (integral_finset_sum _ fun s' _ => h s s').symm

theorem ww_meas {m : ℕ}
    (hs : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v), AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
      (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val α γ ∅ v) (Interface.law b ε P hor d J c R₀ N))
    (α : Lab' b ε P hor d J c R₀ N) (i j) (y y') :
    AEStronglyMeasurable (fun γ => ww b ε P hor c R₀ N ρ τ a m α γ i j y y') (Interface.law b ε P hor d J c R₀ N) := by
  unfold ww avB
  simp only [div_eq_mul_inv]
  refine AEStronglyMeasurable.mul_const ?_ _
  refine Finset.aestronglyMeasurable_fun_sum _ fun s _ => Finset.aestronglyMeasurable_fun_sum _ fun s' _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun k _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ => ?_
  split_ifs
  · exact hs _ _ _ _
  · exact aestronglyMeasurable_const

/-- **`Item10`** from locality, the localized norm, integrability and measurability; `T4 m 10` equals the mean -/
theorem item10_of [Countable (Lab' b ε P hor d J c R₀ N)] (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
    (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a)
    (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ)))
    (hq : FH.W13.Repairs.LocalC q) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N) (hden : DenLoc b ε P hor d J c R₀ N)
    (h8 : LDom b ε P hor d J c R₀ N 8 F)
    (hp : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8)
    (hs : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v), AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
      (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val α γ ∅ v) (Interface.law b ε P hor d J c R₀ N))
    (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    (hI : ∀ m s s' e e' k l, Integrable (I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 10) (Interface.law b ε P hor d J c R₀ N))
    (cs : J86D.Join.Costs) (hc : 1 ≤ cs.linked) :
    Item10 (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) q h₂ (book F hF) f o cs a ρ τ := by
  intro g hg
  filter_upwards [eventually_gt_atTop 0] with m hm hd
  refine ⟨_,⟨fun α ω i j y y' => ww b ε P hor c R₀ N ρ τ a m α ω i j y y',fun α i _ j _ y _ y' _ => ⟨ww_meas (hs m) α i j y y',?_⟩,rfl⟩,?_⟩
  · filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with ω hω
    exact (ww_le F h8 hm (hp m) α i j y y' hω).trans (le_mul_of_one_le_left (hF α.1) hc)
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right hg.le)
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  letI := Fintype.ofFinite (Interface.scalN b ε P hor d J c R₀ N).ι
  letI : Fintype (Lab' b ε P hor d J c R₀ N) := Fintype.ofFinite _
  have h1 (s s' : Bool) : Integrable (fun γ => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 10 γ)
      (Interface.law b ε P hor d J c R₀ N) :=
    integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hI m s s' e e' k l
  have h2 (s s' : Bool) : ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), ∫ γ, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 10 γ
      ∂Interface.law b ε P hor d J c R₀ N = ∫ γ, ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 10 γ
      ∂Interface.law b ε P hor d J c R₀ N := by
    rw [integral_finset_sum _ fun e _ => integrable_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finset_sum _ fun e' _ => integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hI m s s' e e' k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum _ fun l _ => hI m s s' e e' k l]
  unfold T4 J86S.Scope.mean
  simp only [h2]
  rw [avB_int h1]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with ω hω
  refine (ten_eq F hF ao av hq hev hden hm hd f o hω).trans ?_
  exact (tsum_fintype _).symm

end one

/-- **`Item10` for the actual model**: couplings `coupA`, family `ro3`, `ve3`, slots a e = (0,e), any bound F with `LDom`
(it exists: `K8.ldom`). From `EarlierT` alone; the only demand on the costs is 1 ≤ cs.linked. -/
theorem item10 {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N → ∀ (h₂ : 2 ≤ d)
        (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a), LDom b ε P hor d J c R₀ N 8 F →
      ∀ (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (cs : J86D.Join.Costs), 1 ≤ cs.linked →
      haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
      Item10 (P := P) (J := J) (c := c) (R₀ := R₀) (N := N) (FH.W14.coupA b ε hor d h₂) h₂ (book F hF) f o cs
        (fun e => (0,e)) (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) := by
  obtain ⟨R₁,h1,H1⟩ := RQ.keepT hD c hc A 8 hA
  obtain ⟨R₂,h2,H2⟩ := V84K.denLoc hD c hc A hA
  obtain ⟨R₃,h3,H3⟩ := FH.K9.evLoc hD c hc A hA
  refine ⟨max R₁ (max R₂ R₃),h1.trans (le_max_left _ _),?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ F hF h8 f o cs hcs
  simp only [max_le_iff] at hR
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  obtain ⟨h,HK⟩ := H1 R₀ hR.1
  have p0 := FH.W17.probes3_none (J := J) (b := b) (ε := ε) (hor := hor) hD h₂
  have card : max (8:ℝ) (Fintype.card Bool) ≤ 8 := by simp; norm_num
  have hp (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) : Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J (m^2))) 8 :=
    RQ.probes_up card (FH.W13.Phys.cut_probes p0 (bins (J := J) (m^2)).meas (bins (J := J) (m^2)).disj u hu)
  have k (m u hu) := HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (hp m u hu) N hN he
  have sl := FH.W17.slopes3 (b := b) (ε := ε) (hor := hor) (d := d) h₂
  refine item10_of _ h₂ F hF sl.ao sl.av (FH.W14.coupA_local b ε hor d h₂) (H3 R₀ hR.2.2 ε b P hor d J e0 hσ hd h4 N hN he)
    (H2 R₀ hR.2.1 ε b P hor d J e0 hσ hd h4 N hN he) h8 hp (fun m u hu α v => ?_) f o (fun m s s' e e' k' l => ?_) cs hcs
  · refine ((RQ.measuredO (k m u hu) α v).aestronglyMeasurable).congr ?_
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    exact congrFun (RQ.cutJ_in hγ) v
  · have o' := k m _ (u4_mem J m s s' k' l)
    exact FH.V84KF.item_intT hD h₂ (FH.V84KF.tameT_of o') hτ
      (FH.W13.Phys.effI_exp (RQ.eff_intT ⟨_,hp m _ (u4_mem J m s s' k' l)⟩ hτ o')) (RQ.law_okT hτ o').1
      (hp m _ (u4_mem J m s s' k' l)).ordm (hp m _ (u4_mem J m s s' k' l)).ord (by norm_num) _ _ _ 10
end FH.K8
#print axioms FH.K8.item10_of
#print axioms FH.K8.item10
