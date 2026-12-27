/-
I1_AV. The block u{0,3} R A' of (H22) (term 3 of H.13) at one retained history:
the terms as sums over the functions, and the bound of one function against
weights on the bins (`S2_le`), uniform in the number of bins.
-/
import FH.I1_Curr
import FH.I7_Item
import FH.I6_Read

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.I1
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.V84K FH.Q84.Need FH.J86M
open FH.K8 (dc dc_mem near_cut on_lab)
open FH.K9 (Vt ucell)
open FH.V84R (nm)

theorem rowSum {d : ℕ} [NeZero d] {F : Type} [Fintype F] (g : HI.Site d → ℝ) (t : Bool) (G : Coord Bool (Pl d) F → ℂ) :
    ∑ z, V84Z.row g t z * G z = ∑ x, (g x : ℂ) * G (.inl (t,vP d x)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [V84Z.row, zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
  rw [Finset.sum_eq_single t (fun t'' _ h => by simp [h]) (by simp), ← Equiv.sum_comp (vP d)]
  simp
theorem testSum {d : ℕ} [NeZero d] {E : Type} [Fintype E] {M : ℕ} (k : Fin M) (i : E) (G : Coord Bool (Pl d) (Fin M × E) → ℂ) :
    ∑ z, ptest k i z * G z = G (.inr (k,i)) := by
  rw [Fintype.sum_sum_type]
  simp [ptest]

/-- every bin lies in exactly one part of one cell -/
theorem part_split {J m : ℕ} [NeZero J] (hm : 0 < m) (hd : J ∣ m) (s : Bool) (G : ℕ → ℝ → ℝ → ℝ) (l : Fin (m^2)) :
    G (ucell J m l) (loc J m (ucell J m l) l) (loc J m (ucell J m l) (l+1)) = ∑ κ : Fin J, ∑ z, gz J m s κ z (G κ) l := by
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  let κ : Fin J := ⟨ucell J m l, FH.K9.ucell_lt hJ hm hd l.isLt⟩
  have e1 : ∑ κ' : Fin J, ∑ z, gz J m s κ' z (G κ') l = ∑ z, gz J m s κ z (G κ) l :=
    Finset.sum_eq_single κ (fun κ' _ hk => Finset.sum_eq_zero fun z _ => if_neg fun hh => hk (Fin.ext (Finset.mem_filter.1 hh).2.1.symm)) (by simp)
  have e2 : ∑ z, gz J m s κ z (G κ) l = gz J m s κ (side J m s κ l) (G κ) l :=
    Finset.sum_eq_single (side J m s κ l) (fun z _ hz => if_neg fun hh => hz (Finset.mem_filter.1 hh).2.2.symm) (by simp)
  rw [e1, e2]
  exact (if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩)).symm

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ A : ℝ} {N : ℕ} {E : Type} [Fintype E]

variable (b ε P hor c R₀ N) in
/-- the coefficient of one function: event of bin k in slot 0, density of bin l in slot 3 -/
def c2 (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (a : Link d → E) (m : ℕ) (s s' : Bool) (k l : Fin (m^2))
    (α : Lab' b ε P hor d J c R₀ N) (e : Link d) (y : HI.Site d) (γ : HB d J) : ℂ :=
  (Interface.potN b ε P hor d J c R₀ (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2)))
    (cutV b ε hor d τ (bin J (m^2))) N).val α.1 γ ∅ (update (update vacant 0 (some (.inr (k,a e)))) 3 (some (.inl (true,vP d y))))

section gen
variable {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {a : Link d → E}

theorem c2_cf (m : ℕ) (s s' : Bool) (k l : Fin (m^2)) (α : Lab' b ε P hor d J c R₀ N) (e : Link d) (y : HI.Site d) (γ : HB d J) :
    c2 b ε P hor c R₀ N ρ τ a m s s' k l α e y γ =
      cf b ε P hor c R₀ N (none0 J) (one (FH.V84S.pt J m 1 s' l) (u4_mem J m s s' k l true)) (cutO d ρ (bin J (m^2)))
        (cutV b ε hor d τ (bin J (m^2))) α.1 γ ∅ (update vacant 0 (some (.inr (k,a e)))) 3 (vP d y) := by
  have := val_cf (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) (ρ := cutO d ρ (bin J (m^2))) (τ := cutV b ε hor d τ (bin J (m^2)))
    (R := Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (r := none0 J) (r1 := one (FH.V84S.pt J m 1 s' l) (u4_mem J m s s' k l true))
    (fun e : Empty => e.elim) true (fun e => e.elim) (fun _ => rfl) α.1 γ ∅ (update vacant 0 (some (.inr (k,a e)))) 3 (vP d y)
  rw [← this]
  unfold c2
  rw [ren_up]
  congr 3

variable (b ε P hor c R₀ N ρ τ a) in
/-- one function, one bond, one density label: weights G on the bins k, g on the bins l -/
def S2 (m : ℕ) (s s' : Bool) (G : Fin (m^2) → ℂ) (g : Fin (m^2) → ℝ) (α : Lab' b ε P hor d J c R₀ N) (e : Link d) (y : HI.Site d) (γ : HB d J) : ℂ :=
  ∑ k, G k * (Complex.I * ∑ l, (g l : ℂ) * c2 b ε P hor c R₀ N ρ τ a m s s' k l α e y γ)

variable {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ}

theorem S2_le (h : Relates 8 b ε P hor d J c R₀ N) (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ}
    (he : Ev b ε hor d J (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))) {s s' : Bool} {G : Fin (m^2) → ℂ} {g : Fin (m^2) → ℝ}
    {B bb : ℝ} (hB : 0 ≤ B) (hG : ∀ k, ‖G k‖ ≤ B) (hg : Part g (fun l : Fin (m^2) => FH.V84S.pt J m 1 s' l) bb) (α : Lab' b ε P hor d J c R₀ N)
    (e : Link d) (y : HI.Site d) {γ : HB d J} (hγ : γ ∈ Tz d J) : ‖S2 b ε P hor c R₀ N ρ τ a m s s' G g α e y γ‖ ≤ B * (bb * F α.1) := by
  have k0 := ev_den (K := Fin (m^2)) (u := fun l : Fin (m^2) => FH.V84S.pt J m 1 s' l) h h8 he (fun l => u4_mem J m s s' l l true) hg (fun k => (k,a e)) (fun k k' hk => (Prod.mk.inj hk).1)
    (i := 3) (i' := 0) (by decide) (vP d y) α.1 hγ ∅
  unfold S2
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left k0 hB))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  refine mul_le_mul (hG k) (le_of_eq ?_) (norm_nonneg _) hB
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [c2_cf]

theorem S2_sub (m : ℕ) (s s' : Bool) (G G' : Fin (m^2) → ℂ) (g : Fin (m^2) → ℝ) (α : Lab' b ε P hor d J c R₀ N) (e y) (γ : HB d J) :
    S2 b ε P hor c R₀ N ρ τ a m s s' G g α e y γ - S2 b ε P hor c R₀ N ρ τ a m s s' G' g α e y γ =
      S2 b ε P hor c R₀ N ρ τ a m s s' (fun k => G k - G' k) g α e y γ := by
  unfold S2; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
theorem S2_sum {ι : Type} (T : Finset ι) (m : ℕ) (s s' : Bool) (G : Fin (m^2) → ℂ) (g : ι → Fin (m^2) → ℝ) (α : Lab' b ε P hor d J c R₀ N) (e y) (γ : HB d J) :
    S2 b ε P hor c R₀ N ρ τ a m s s' G (fun l => ∑ i ∈ T, g i l) α e y γ = ∑ i ∈ T, S2 b ε P hor c R₀ N ρ τ a m s s' G (g i) α e y γ := by
  unfold S2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  rw [Finset.sum_mul]
/-- by the cells of the bins k -/
theorem S2_cells {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (s s' : Bool) (G : Fin (m^2) → ℂ) (g : Fin (m^2) → ℝ) (α : Lab' b ε P hor d J c R₀ N) (e y) (γ : HB d J) :
    S2 b ε P hor c R₀ N ρ τ a m s s' G g α e y γ =
      ∑ κ : Fin J, S2 b ε P hor c R₀ N ρ τ a m s s' (fun k => if ucell J m k = κ then G k else 0) g α e y γ := by
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  unfold S2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (⟨ucell J m k, FH.K9.ucell_lt hJ hm hd k.isLt⟩ : Fin J) (fun κ _ hk => if_neg fun h => hk (Fin.ext h.symm)) (by simp), if_pos rfl]

/-- the site sums over the density label vanish -/
theorem c2_zero {m : ℕ} {s s' : Bool} {k l : Fin (m^2)}
    (hz : ZeroT b ε P hor d J c R₀ N (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (α : Lab' b ε P hor d J c R₀ N) (e : Link d) {γ : HB d J} (hγ : γ ∈ Tz d J) : ∑ y, c2 b ε P hor c R₀ N ρ τ a m s s' k l α e y γ = 0 := by
  have := (hz α.1 γ hγ ∅ true).leg (update vacant 0 (some (.inr (k,a e)))) 3
  rw [← Equiv.sum_comp (vP d)] at this
  exact this
end gen

section conc
set_option maxHeartbeats 1000000
variable (h₂ : 2 ≤ d)
local notation "ρ3" => FH.W17.ro3 b ε hor d h₂
local notation "τ3" => FH.W17.ve3 b ε hor d h₂
local notation "𝐐" => path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂

variable (b ε P hor c R₀ N) in
/-- the increment of the current over the bin l, in the time of its cell -/
def Am (m : ℕ) (e : Link d) (l : Fin (m^2)) (γ : HB d J) : ℝ :=
  (𝐐).inc (𝐐).A e (ucell J m l) (loc J m (ucell J m l) l) (loc J m (ucell J m l) (l+1)) γ

variable {Cs δ₀ : ℝ} (hD : D.Good) (h : RQ.EarlierT b ε P hor d J c R₀ A N)
  (hm : AllMom b ε P hor d J c R₀ N) (hloc : LocT b ε hor d (FH.W14.coupA b ε hor d h₂) h₂ P J c R₀ N) (h9 : FH.C86Q.Wire.H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)

include hD h hm hloc h9 hν hδ hC in
theorem read_Am {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (l : Fin (m^2)) (r : Readout J Bool)
    (p : Fin 4 → Coord Bool (Pl d) (Fin (m^2) × FH.W17.Ev3 d) → ℂ) (i : Fin 4) (e : Link d) (hp : p i = ptest l (0,e)) {γ : HB d J} (hγ : γ ∈ Ts d J) :
    ∑ j, V84Z.sl (p i) (V84Z.slope d J (cutO d ρ3 (bin J (m^2))) γ j) +
      V84Z.blk p ((Interface.potN b ε P hor d J c R₀ r (cutO d ρ3 (bin J (m^2))) (cutV b ε hor d τ3 (bin J (m^2))) N).on Finset.univ γ ∅) {i} =
      Complex.I * (Am b ε P hor c R₀ N h₂ m e l γ : ℂ) := by
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  exact FH.I6.read_A h₂ hD h hm hloc h9 hν hδ hC l (ucell J m l) (s := loc J m (ucell J m l) l) (t := loc J m (ucell J m l) (l+1))
    (by have := (FH.K9.bin_cell hJ hm0 hd l).1; unfold loc; linarith) (by unfold loc; ring) (by unfold loc; ring) r p i e hp γ hγ

include hD h hm hloc h9 hν hδ hC in
theorem i4_two [Fintype (Lab' b ε P hor d J c R₀ N)] (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) {m : ℕ} (hm0 : 0 < m) (hd : J ∣ m) (s s' : Bool)
    (e e' : Link d) (k l : Fin (m^2)) {γ : HB d J} (hγ : γ ∈ Ts d J) :
    I4 b ε P hor (J := J) c R₀ ρ3 τ3 N f o (fun e => (0,e)) m s s' e e' k l 2 γ =
      (∑ α : Lab' b ε P hor d J c R₀ N, ∑ y, (f e' y : ℂ) * c2 b ε P hor c R₀ N ρ3 τ3 (fun e => (0,e)) m s s' k l α e y γ) *
        FH.I7.Ga b ε P hor c R₀ N f o m γ e s k * (Complex.I * (Am b ε P hor c R₀ N h₂ m e' l γ : ℂ)) := by
  have um := u4_mem J m s s' k l
  have r1 := FH.K9.read_Vc (b := b) (ε := ε) (P := P) (c := c) (R₀ := R₀) (N := N) (ρ := cutO d ρ3 (bin J (m^2)))
    (τ := cutV b ε hor d τ3 (bin J (m^2))) hD h₂ um false (f e) 1 (p4 (d := d) (f e) (f e') ((0,e) : FH.W17.Ev3 d) (0,e') k l) rfl γ
  have r2 := read_Am h₂ hD h hm hloc h9 hν hδ hC hm0 hd l (Readout.sample (u4 J m s s' k l) um) (p4 (d := d) (f e) (f e') ((0,e) : FH.W17.Ev3 d) (0,e') k l) 2 e' rfl hγ
  change V84Z.blk (p4 (d := d) (f e) (f e') ((0,e) : FH.W17.Ev3 d) (0,e') k l) _ {0,3} * (_ + _ + -(o e : ℂ)) * (_ + _) = _
  rw [r1, r2]
  have v1 : FH.I7.Ga b ε P hor c R₀ N f o m γ e s k = FH.K9.Vc b ε P hor c R₀ N (f e) (u4 J m s s' k l false) (um false) γ + -(o e : ℂ) := by
    unfold FH.I7.Ga
    rw [show Vt b ε P hor J c R₀ N (f e) (FH.V84S.pt J m 1 s k) γ = _ from FH.K9.Vt_in _ (um false) γ, sub_eq_add_neg]
  rw [v1]
  congr 2
  rw [Sw.blk_two _ (by decide)]
  change ∑ z, ptest k ((0,e) : FH.W17.Ev3 d) z * ∑ z1, V84Z.row (f e') true z1 * _ = _
  rw [testSum, rowSum]
  simp only [on_lab, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl
end conc
end FH.I1
#print axioms FH.I1.S2_le
#print axioms FH.I1.read_Am
#print axioms FH.I1.i4_two
