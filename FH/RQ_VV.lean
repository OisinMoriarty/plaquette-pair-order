/-
RQ_VV. The block u{1,3} A A' of (H22) (term 2 of H.13, `V84K.Item1`) at one retained history, for `coupA`, `ro3`, `ve3`.
* `i4_one`   the term as a sum over the functions, with both currents read as I * increment over the bin (`I1.read_Am`);
* `S_le`     one function against real weights on the two families of bins (`I1.den_den`), uniform in the number of bins;
* `cent`     both columns may be centred at any site, by the zero site sums;
* `total`    Σ over the bonds and bins = sum over cells i, parts z z' of `Vz`; z = z' = 0 is the representation, the rest is small.
-/
import FH.I1_AV
import FH.V84K_Zero

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.RQ.VV
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.V84K FH.Q84.Need FH.J86M FH.I1
open FH.K8 (on_lab)
open FH.K9 (ucell)

/-- centring in both variables -/
theorem cent {Y : Type} [Fintype Y] (M : Y → Y → ℂ) (h1 : ∀ y', ∑ y, M y y' = 0) (h2 : ∀ y, ∑ y', M y y' = 0) (a a' : Y → ℂ) (B B' : ℂ) :
    ∑ y, ∑ y', (a y - B) * ((a' y' - B') * M y y') = ∑ y, ∑ y', a y * (a' y' * M y y') := by
  have e1 (y) : ∑ y', (a' y' - B') * M y y' = ∑ y', a' y' * M y y' := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, mul_zero, sub_zero]
  have e2 : ∑ y, ∑ y', a' y' * M y y' = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun y' _ => by rw [← Finset.mul_sum, h1, mul_zero]
  simp only [← Finset.mul_sum, e1]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, e2, mul_zero, sub_zero]

theorem shuf4 {A B K L : Type} [Fintype A] [Fintype B] [Fintype K] [Fintype L] (g : A → B → K → L → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, g i j k l = ∑ k, ∑ l, ∑ i, ∑ j, g i j k l := by
  have h := Fintype.sum_equiv (⟨fun p => (p.2.2.1,p.2.2.2,p.1,p.2.1),fun p => (p.2.2.1,p.2.2.2,p.1,p.2.1),
    fun _ => rfl,fun _ => rfl⟩ : A × B × K × L ≃ K × L × A × B) (fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => g p.2.2.1 p.2.2.2 p.1 p.2.1) fun _ => rfl
  simpa only [Fintype.sum_prod_type] using h

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ A : ℝ} {N : ℕ} {E : Type} [Fintype E]

variable (b ε P hor c R₀ N) in
/-- the coefficient of one function: density of the bin k in slot 1, of the bin l in slot 3 -/
def d2 (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (m : ℕ) (s s' : Bool) (k l : Fin (m^2))
    (α : Lab' b ε P hor d J c R₀ N) (y y' : HI.Site d) (γ : HB d J) : ℂ :=
  (Interface.potN b ε P hor d J c R₀ (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2)))
    (cutV b ε hor d τ (bin J (m^2))) N).val α.1 γ ∅ (update (update vacant 1 (some (.inl (false,vP d y)))) 3 (some (.inl (true,vP d y'))))

section gen
variable {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

theorem d2_two (m : ℕ) (s s' : Bool) (k l : Fin (m^2)) (α : Lab' b ε P hor d J c R₀ N) (y y' : HI.Site d) (γ : HB d J) :
    d2 b ε P hor c R₀ N ρ τ m s s' k l α y y' γ =
      I1.two b ε P hor c R₀ N (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 1 3 (one (FH.V84S.pt J m 1 s k) (u4_mem J m s s' k l false))
        (one (FH.V84S.pt J m 1 s' l) (u4_mem J m s s' k l true)) α.1 γ ∅ (vP d y) (vP d y') := by
  have := val_cf (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) (ρ := cutO d ρ (bin J (m^2))) (τ := cutV b ε hor d τ (bin J (m^2)))
    (R := Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (r := one (FH.V84S.pt J m 1 s k) (u4_mem J m s s' k l false))
    (r1 := one (FH.V84S.pt J m 1 s' l) (u4_mem J m s s' k l true))
    (fun _ : Unit => false) true (fun _ _ => rfl) (fun _ => rfl) α.1 γ ∅ (update vacant 1 (some (.inl ((), vP d y)))) 3 (vP d y')
  unfold I1.two
  rw [← this]
  unfold d2
  rw [ren_up]
  congr 3

variable (b ε P hor c R₀ N ρ τ) in
/-- one function, two density labels, weights on the bins -/
def S (m : ℕ) (s s' : Bool) (g g' : Fin (m^2) → ℝ) (α : Lab' b ε P hor d J c R₀ N) (y y' : HI.Site d) (γ : HB d J) : ℂ :=
  ∑ k, ∑ l, (g k : ℂ) * ((g' l : ℂ) * d2 b ε P hor c R₀ N ρ τ m s s' k l α y y' γ)

variable {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ}

theorem S_le (h : Relates 8 b ε P hor d J c R₀ N) (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ}
    (he : Ev b ε hor d J (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))) {s s' : Bool} {g g' : Fin (m^2) → ℝ} {bb bb' : ℝ}
    (hg : Part g (fun l : Fin (m^2) => FH.V84S.pt J m 1 s l) bb) (hg' : Part g' (fun l : Fin (m^2) => FH.V84S.pt J m 1 s' l) bb')
    (α : Lab' b ε P hor d J c R₀ N) (y y' : HI.Site d) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    ‖S b ε P hor c R₀ N ρ τ m s s' g g' α y y' γ‖ ≤ bb * bb' * F α.1 := by
  have k0 := den_den (u := fun l : Fin (m^2) => FH.V84S.pt J m 1 s l) (u' := fun l : Fin (m^2) => FH.V84S.pt J m 1 s' l) h h8 he
    (fun l => u4_mem J m s s' l l false) hg (fun l => u4_mem J m s s' l l true) hg' (i := 1) (i' := 3) (by decide) (vP d y) (vP d y') α.1 hγ ∅
  refine le_trans (le_of_eq ?_) k0
  unfold S
  simp only [d2_two]

theorem S_sum {ι ι' : Type} [Fintype ι] [Fintype ι'] (m : ℕ) (s s' : Bool) (g : ι → Fin (m^2) → ℝ) (g' : ι' → Fin (m^2) → ℝ)
    (α : Lab' b ε P hor d J c R₀ N) (y y') (γ : HB d J) :
    S b ε P hor c R₀ N ρ τ m s s' (fun k => ∑ i, g i k) (fun l => ∑ j, g' j l) α y y' γ =
      ∑ i, ∑ j, S b ε P hor c R₀ N ρ τ m s s' (g i) (g' j) α y y' γ := by
  have r : ∑ i, ∑ j, S b ε P hor c R₀ N ρ τ m s s' (g i) (g' j) α y y' γ =
      ∑ k, ∑ l, ∑ i, ∑ j, (g i k : ℂ) * ((g' j l : ℂ) * d2 b ε P hor c R₀ N ρ τ m s s' k l α y y' γ) := by
    unfold S
    exact shuf4 _
  rw [r]
  unfold S
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]

theorem d2_left {m : ℕ} {s s' : Bool} {k l : Fin (m^2)}
    (hz : ZeroT b ε P hor d J c R₀ N (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (α : Lab' b ε P hor d J c R₀ N) (y' : HI.Site d) {γ : HB d J} (hγ : γ ∈ Tz d J) : ∑ y, d2 b ε P hor c R₀ N ρ τ m s s' k l α y y' γ = 0 := by
  have := (hz α.1 γ hγ ∅ false).leg (update vacant 3 (some (.inl (true,vP d y')))) 1
  rw [← Equiv.sum_comp (vP d)] at this
  rw [← this]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold d2
  rw [update_comm (by decide)]
  rfl
theorem d2_right {m : ℕ} {s s' : Bool} {k l : Fin (m^2)}
    (hz : ZeroT b ε P hor d J c R₀ N (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (α : Lab' b ε P hor d J c R₀ N) (y : HI.Site d) {γ : HB d J} (hγ : γ ∈ Tz d J) : ∑ y', d2 b ε P hor c R₀ N ρ τ m s s' k l α y y' γ = 0 := by
  have := (hz α.1 γ hγ ∅ true).leg (update vacant 1 (some (.inl (false,vP d y)))) 3
  rw [← Equiv.sum_comp (vP d)] at this
  exact this

/-- locality in the two density labels -/
theorem d2_loc (hden : DenLoc b ε P hor d J c R₀ N) (hF : ∀ a, 0 ≤ F a) {m : ℕ} {s s' : Bool} {k l : Fin (m^2)} (α : Lab' b ε P hor d J c R₀ N)
    (y y' : J86.Cell d J) (h : ¬ (y ∈ (book F hF).X α ∧ y' ∈ (book F hF).X α))
    (h1 : (y.2:ℝ) ≤ FH.V84S.pt J m 1 s k ∧ FH.V84S.pt J m 1 s k ≤ y.2 + 1) (h2 : (y'.2:ℝ) ≤ FH.V84S.pt J m 1 s' l ∧ FH.V84S.pt J m 1 s' l ≤ y'.2 + 1)
    {γ : HB d J} (hγ : γ ∈ Tz d J) : d2 b ε P hor c R₀ N ρ τ m s s' k l α y.1 y'.1 γ = 0 := by
  have mem (z : J86.Cell d J) (hz : V84K.cl (vP d z.1) z.2 ∈ (Interface.scalN b ε P hor d J c R₀ N).sup α.1) : z ∈ (book F hF).X α := by
    have := unit_mem hz
    have e : unit (V84K.cl (vP d z.1) z.2) = z := by unfold unit V84K.cl; simp
    rwa [e] at this
  rcases not_and_or.1 h with h | h
  · exact hden _ (u4_mem J m s s' k l) _ _ false (vP d y.1) y.2 h1.1 h1.2 α.1 (fun q => h (mem y q)) γ hγ ∅ _ ⟨1, by simp [update]⟩
  · exact hden _ (u4_mem J m s s' k l) _ _ true (vP d y'.1) y'.2 h2.1 h2.2 α.1 (fun q => h (mem y' q)) γ hγ ∅ _ ⟨3, by simp [update]⟩
end gen

section conc
variable (h₂ : 2 ≤ d)
local notation "ρ3" => FH.W17.ro3 b ε hor d h₂
local notation "τ3" => FH.W17.ve3 b ε hor d h₂
local notation "𝐐" => path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂

variable (b ε P hor c R₀ N) in
/-- the centred column at the label y -/
def Cw (f : Link d → HI.Site d → ℝ) (x0 y : HI.Site d) (κ : ℕ) (γ : HB d J) (s t : ℝ) : ℝ :=
  (𝐐).X (𝐐).A (fun e => f e y - f e x0) κ s t γ

variable (b ε P hor c R₀ N) in
/-- the part z, z' of the cells i.1, i.2 -/
def Vz (f : Link d → HI.Site d → ℝ) (x0 : HI.Site d) (m : ℕ) (α : Lab' b ε P hor d J c R₀ N) (i : VV d J) (z z' : Fin 3) (γ : HB d J) : ℂ :=
  avB fun s s' => -S b ε P hor c R₀ N ρ3 τ3 m s s' (gz J m s i.1.2 z (Cw b ε P hor c R₀ N h₂ f x0 i.1.1 i.1.2 γ))
    (gz J m s' i.2.2 z' (Cw b ε P hor c R₀ N h₂ f x0 i.2.1 i.2.2 γ)) α i.1.1 i.2.1 γ

variable {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ}

theorem Vz_le (h : Relates 8 b ε P hor d J c R₀ N) (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ}
    (he : Ev b ε hor d J (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2)))) {f : Link d → HI.Site d → ℝ} {x0 : HI.Site d}
    {α : Lab' b ε P hor d J c R₀ N} {i : VV d J} {z z' : Fin 3} {γ : HB d J} (hγ : γ ∈ Tz d J) {bb bb' : ℝ}
    (hg : ∀ s, Part (gz J m s i.1.2 z (Cw b ε P hor c R₀ N h₂ f x0 i.1.1 i.1.2 γ)) (fun l : Fin (m^2) => FH.V84S.pt J m 1 s l) bb)
    (hg' : ∀ s, Part (gz J m s i.2.2 z' (Cw b ε P hor c R₀ N h₂ f x0 i.2.1 i.2.2 γ)) (fun l : Fin (m^2) => FH.V84S.pt J m 1 s l) bb') :
    ‖Vz b ε P hor c R₀ N h₂ f x0 m α i z z' γ‖ ≤ bb * bb' * F α.1 :=
  avB_norm fun s s' => by rw [norm_neg]; exact S_le h h8 he (hg s) (hg' s') α _ _ hγ

theorem Vz_loc (hden : DenLoc b ε P hor d J c R₀ N) (hF : ∀ a, 0 ≤ F a) {m : ℕ} (f : Link d → HI.Site d → ℝ) (x0 : HI.Site d)
    (α : Lab' b ε P hor d J c R₀ N) (i : VV d J) (hi : i ∉ vvLabels ((book F hF).X α)) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    Vz b ε P hor c R₀ N h₂ f x0 m α i 0 0 γ = 0 := by
  have hi' : ¬ (i.1 ∈ (book F hF).X α ∧ i.2 ∈ (book F hF).X α) := fun h => hi (Finset.mem_product.2 h)
  unfold Vz avB
  rw [Finset.sum_eq_zero, zero_div]
  refine fun s _ => Finset.sum_eq_zero fun s' _ => neg_eq_zero.2 ?_
  unfold S
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  by_cases hk : k ∈ part J m s i.1.2 0
  · by_cases hl : l ∈ part J m s' i.2.2 0
    · rw [d2_loc hden hF α i.1 i.2 hi' (inner_time i.1.2.isLt hk) (inner_time i.2.2.isLt hl) hγ, mul_zero, mul_zero]
    · unfold gz; rw [if_neg hl]; simp
  · unfold gz; rw [if_neg hk]; simp

variable {Cs δ₀ : ℝ} (hD : D.Good) (h : RQ.EarlierT b ε P hor d J c R₀ A N)
  (hm : AllMom b ε P hor d J c R₀ N) (hloc : LocT b ε hor d (FH.W14.coupA b ε hor d h₂) h₂ P J c R₀ N) (h9 : FH.C86Q.Wire.H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)

set_option maxHeartbeats 1000000 in
include hD h hm hloc h9 hν hδ hC in
theorem i4_one [Fintype (Lab' b ε P hor d J c R₀ N)] (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (s s' : Bool)
    (e e' : Link d) (k l : Fin (m^2)) {γ : HB d J} (hγ : γ ∈ Ts d J) :
    I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o (fun e => (0,e)) m s s' e e' k l 1 γ =
      (∑ α : Lab' b ε P hor d J c R₀ N, ∑ y, ∑ y', (f e y : ℂ) * ((f e' y' : ℂ) * d2 b ε P hor c R₀ N ρ3 τ3 m s s' k l α y y' γ)) *
        (Complex.I * (Am b ε P hor c R₀ N h₂ m e k γ : ℂ)) * (Complex.I * (Am b ε P hor c R₀ N h₂ m e' l γ : ℂ)) := by
  have um := u4_mem J m s s' k l
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  have rd1 (l0 : Fin (m^2)) (i : Fin 4) (e0 : Link d) (hp : p4 (d := d) (f e) (f e') ((0,e) : FH.W17.Ev3 d) (0,e') k l i = ptest l0 (0,e0)) :
      ∑ j, V84Z.sl (p4 (d := d) (f e) (f e') ((0,e) : FH.W17.Ev3 d) (0,e') k l i) (V84Z.slope d J (cutO d ρ3 (bin J (m^2))) γ j) +
      V84Z.blk (p4 (d := d) (f e) (f e') ((0,e) : FH.W17.Ev3 d) (0,e') k l) ((Interface.potN b ε P hor d J c R₀ (Readout.sample (u4 J m s s' k l) um)
        (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2))) N).on Finset.univ γ ∅) {i} =
      Complex.I * (Am b ε P hor c R₀ N h₂ m e0 l0 γ : ℂ) :=
    FH.I6.read_A h₂ hD h hm hloc h9 hν hδ hC l0 (ucell J m l0) (s := loc J m (ucell J m l0) l0) (t := loc J m (ucell J m l0) (l0+1))
      (by have := (FH.K9.bin_cell hJ hm0 hd l0).1; unfold loc; linarith) (by unfold loc; ring) (by unfold loc; ring) _ _ i e0 hp γ hγ
  have r1 := rd1 k 0 e rfl
  have r2 := rd1 l 2 e' rfl
  change V84Z.blk (p4 (d := d) (f e) (f e') ((0,e) : FH.W17.Ev3 d) (0,e') k l) _ {1,3} * (_ + _) * (_ + _) = _
  rw [r1, r2]
  congr 2
  rw [Sw.blk_two _ (by decide)]
  change ∑ z, V84Z.row (f e) false z * ∑ z1, V84Z.row (f e') true z1 * _ = _
  rw [rowSum]
  have r (y : HI.Site d) := rowSum (f e') true fun z1 => (Interface.potN b ε P hor d J c R₀ (Readout.sample (u4 J m s s' k l) um) (cutO d ρ3 (bin J (m^2)))
    (cutV b ε hor d τ3 (bin J (m^2))) N).on Finset.univ γ ∅ (update (update vacant 1 (some (.inl (false,vP d y)))) 3 (some z1))
  refine (Finset.sum_congr rfl fun y _ => congrArg (fun x => (f e y : ℂ) * x) (r y)).trans ?_
  simp only [on_lab, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  rfl
end conc
end FH.RQ.VV
#print axioms FH.RQ.VV.Vz_le
#print axioms FH.RQ.VV.Vz_loc
#print axioms FH.RQ.VV.i4_one
