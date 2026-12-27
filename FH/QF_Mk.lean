/-
FH.QF_Mk: **the common mesh and the cubes of the field** (Lemma D.13.1): first inner planes in the residue class and phase, the cubes `V q`, their sides, planes and lattice. No axioms, no `sorry`.
-/
import FH.QF_Pure
import FH.QF_Mesh
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
/-- first inner plane -/
def aX (o : ℤ) (per : ℕ) (lo L : ℝ) (m M : ℕ) : ℤ := o + per * ⌊(lo + (L - ((M - 2 : ℕ) : ℝ) * m) / 2 - o) / per⌋
def aT (θ cP lo L : ℝ) (m M : ℕ) : ℝ := θ + cP * ⌊(lo + (L - ((M - 2 : ℕ) : ℝ) * m) / 2) / cP⌋
theorem fl_near {p y : ℝ} (hp : 0 < p) : |p * ⌊y / p⌋ - y| ≤ p ∧ p * ⌊y / p⌋ ≤ y ∧ y < p * ⌊y / p⌋ + p := by
  have a := Int.floor_le (y / p); have b := Int.lt_floor_add_one (y / p)
  rw [le_div_iff₀ hp] at a; rw [div_lt_iff₀ hp] at b
  have a' : p * ⌊y / p⌋ ≤ y := by linarith
  have b' : y < p * ⌊y / p⌋ + p := by linarith
  exact ⟨by rw [abs_le]; constructor <;> linarith, a', b'⟩
theorem out_w {a lo L m cP ε : ℝ} {M : ℕ} (hM : 2 ≤ M) (h : |a - (lo + (L - ((M - 2 : ℕ) : ℝ) * m) / 2)| ≤ cP) (hL : |L - M * m| ≤ 2 * ε) : |(a - lo) - m| ≤ ε + cP ∧ |(lo + L - (a + ((M - 2 : ℕ) : ℝ) * m)) - m| ≤ ε + cP := by
  rw [Nat.cast_sub hM] at *; push_cast at *
  rw [abs_le] at h hL; constructor <;> rw [abs_le] <;> constructor <;> nlinarith [h.1, h.2, hL.1, hL.2]
/-- data of the mesh -/
structure Hm (Q : Box) (k cP : ℝ) (qP m Jm n : ℕ) : Prop where
  lat : Q.OnLattice
  L1 : |(Q.L1 : ℝ) - Q.s| ≤ k
  L2 : |(Q.L2 : ℝ) - Q.s| ≤ k
  len : |Q.len - Q.s| ≤ k
  q0 : 0 < qP
  cPq : cP = b₀ * qP
  mq : b₀ * qP ∣ m
  ms : |(m : ℝ) - Q.s / 2 ^ Jm| ≤ cP / 2
  J1 : 1 ≤ Jm
  big : (k / 2 + cP * 2 ^ Jm / 4 + cP) ≤ 2 ^ n ∧ (8192 : ℝ) ≤ m / 2 ^ n
def κG (k cP : ℝ) (Jm : ℕ) : ℝ := k / 2 + cP * 2 ^ Jm / 4 + cP
variable {Q : Box} {k cP θ : ℝ} {qP m Jm n : ℕ}
/-- the grid of the mesh of phase `θ` -/
def Gθ (Q : Box) (cP : ℝ) (qP m Jm n : ℕ) (θ : ℝ) : Gd :=
  GG Q Q.ph.o (aX Q.ph.o.1 (b₀ * qP) Q.x1 Q.L1 m (2 ^ Jm)) (aX Q.ph.o.2 (b₀ * qP) Q.x2 Q.L2 m (2 ^ Jm)) (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) n
theorem Hm.per (h : Hm Q k cP qP m Jm n) : 0 < cP ∧ (((b₀ * qP : ℕ) : ℝ) = cP) := by
  have := h.q0; have b : 0 < b₀ := by norm_num [b₀]
  refine ⟨?_, by rw [h.cPq]; push_cast; ring⟩
  rw [h.cPq]; have : 0 < b₀ * qP := Nat.mul_pos b this; exact_mod_cast this
theorem Hm.M2 (h : Hm Q k cP qP m Jm n) : 2 ≤ 2 ^ Jm := by have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h.J1; simpa using this
theorem Hm.sh (h : Hm Q k cP qP m Jm n) (hθ : θ ∈ Set.Ico 0 cP) : Sh Q Q.ph.o (aX Q.ph.o.1 (b₀ * qP) Q.x1 Q.L1 m (2 ^ Jm)) (aX Q.ph.o.2 (b₀ * qP) Q.x2 Q.L2 m (2 ^ Jm)) (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) n (κG k cP Jm) := by
  obtain ⟨l1, l2, l3, l4⟩ := h.lat
  obtain ⟨c0, pc⟩ := h.per
  have M2 := h.M2
  have k0 : 0 ≤ k := (abs_nonneg _).trans h.L1
  have hp : (0:ℝ) < 2 ^ Jm := by positivity
  have Mm : |Q.s - ((2 ^ Jm : ℕ) : ℝ) * m| ≤ 2 ^ Jm * (cP / 2) := by
    push_cast
    have : Q.s - 2 ^ Jm * (m : ℝ) = -(2 ^ Jm * ((m : ℝ) - Q.s / 2 ^ Jm)) := by field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left h.ms hp.le
  have LM : ∀ {L : ℝ}, |L - Q.s| ≤ k → |L - ((2 ^ Jm : ℕ) : ℝ) * m| ≤ 2 * (k / 2 + cP * 2 ^ Jm / 4) := fun {L} hL => by
    have := abs_sub_le L Q.s (((2 ^ Jm : ℕ) : ℝ) * m); linarith
  have bd : (b₀ : ℤ) ∣ ((b₀ * qP : ℕ) : ℤ) := by push_cast; exact Dvd.intro _ rfl
  have X : ∀ (o lo : ℤ) (L : ℕ), |(L : ℝ) - Q.s| ≤ k → |((aX o (b₀ * qP) lo L m (2 ^ Jm) : ℝ) - lo) - m| ≤ κG k cP Jm ∧ |((lo : ℝ) + L - (aX o (b₀ * qP) lo L m (2 ^ Jm) + ((2 ^ Jm - 2 : ℕ) : ℝ) * m)) - m| ≤ κG k cP Jm := fun o lo L hL => by
    refine out_w (cP := cP) M2 ?_ (LM hL)
    have f := (fl_near (y := (lo : ℝ) + ((L:ℝ) - ((2 ^ Jm - 2 : ℕ) : ℝ) * m) / 2 - o) c0).1
    unfold aX; push_cast; rw [show (b₀ : ℝ) * qP = cP from h.cPq.symm]
    refine le_trans (le_of_eq ?_) f
    congr 1; ring
  refine ⟨M2, by unfold κG; positivity, (Dvd.intro _ rfl).trans h.mq, l1, l2, l3, l4, ?_, ?_, X _ _ _ h.L1, X _ _ _ h.L2, ?_, h.big⟩
  · unfold aX; rw [add_sub_cancel_left]; exact Dvd.dvd.mul_right bd _
  · unfold aX; rw [add_sub_cancel_left]; exact Dvd.dvd.mul_right bd _
  · have : Q.t1 = Q.t0 + Q.len := rfl
    rw [this]; refine out_w (cP := cP) M2 ?_ (LM h.len)
    obtain ⟨f1, f2, f3⟩ := fl_near (y := Q.t0 + (Q.len - ((2 ^ Jm - 2 : ℕ) : ℝ) * m) / 2) c0
    unfold aT; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
theorem Hm.ok (h : Hm Q k cP qP m Jm n) (hθ : θ ∈ Set.Ico 0 cP) : (Gθ Q cP qP m Jm n θ).Ok Q (m / 2 ^ n - 257) := GG_ok (h.sh hθ)
/-! ### the cubes -/
abbrev Dq := ℕ × ℕ × ℕ × ℕ
def qlo (Jm : ℕ) (q : Dq) (k : Fin 3) : ℕ := K.ix q k * 2 ^ (Jm - q.1)
def qhi (Jm : ℕ) (q : Dq) (k : Fin 3) : ℕ := (K.ix q k + 1) * 2 ^ (Jm - q.1)
def qs (Jm m : ℕ) (q : Dq) : ℝ := 2 ^ (Jm - q.1) * m
/-- what is used of the cubes of the field -/
structure Fc3 (I : Finset Dq) (Jm : ℕ) : Prop where
  j : ∀ q ∈ I, 1 ≤ q.1 ∧ q.1 ≤ Jm
  ix' : ∀ q ∈ I, ∀ k, K.ix q k < 2 ^ q.1
  un : ∀ x ∈ cube, ∃! q, q ∈ I ∧ x ∈ dyCube q
theorem Fc3.fam {I : Finset Dq} (h : Fc3 I Jm) : Fam I (2 ^ Jm) (qlo Jm) (qhi Jm) := by
  have pw : ∀ q ∈ I, 2 ^ q.1 * 2 ^ (Jm - q.1) = 2 ^ Jm := fun q hq => by rw [← pow_add]; congr 1; have := (h.j q hq).2; omega
  refine ⟨fun q hq k => ⟨Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity), ?_⟩, fun c hc => ?_⟩
  · rw [← pw q hq]; exact Nat.mul_le_mul_right _ (h.ix' q hq k)
  · have hp : (0:ℝ) < 2 ^ Jm := by positivity
    have c' := mem_cel.1 hc
    let x : V3_D := fun k => ((c k : ℝ) + 1 / 2) / 2 ^ Jm
    have hx : x ∈ cube := fun k _ => ⟨by show (0:ℝ) < ((c k : ℝ) + 1 / 2) / 2 ^ Jm; positivity, by
      show ((c k : ℝ) + 1 / 2) / 2 ^ Jm < 1
      rw [div_lt_one hp]; have : ((c k + 1 : ℕ) : ℝ) ≤ ((2 ^ Jm : ℕ) : ℝ) := Nat.cast_le.2 (c' k); push_cast at this; linarith⟩
    have key : ∀ q ∈ I, (x ∈ dyCube q ↔ ∀ k, qlo Jm q k ≤ c k ∧ c k < qhi Jm q k) := fun q hq => by
      have e : ∀ k, (x k ∈ Set.Ico ((K.ix q k : ℝ) / 2 ^ q.1) ((K.ix q k + 1 : ℝ) / 2 ^ q.1)) ↔ qlo Jm q k ≤ c k ∧ c k < qhi Jm q k := fun k => by
        have pr : (2:ℝ) ^ Jm = 2 ^ q.1 * 2 ^ (Jm - q.1) := by exact_mod_cast (pw q hq).symm
        have p1 : (0:ℝ) < 2 ^ q.1 := by positivity
        have p2 : (0:ℝ) < 2 ^ (Jm - q.1) := by positivity
        have e1 : ∀ y : ℝ, y / 2 ^ q.1 = y * 2 ^ (Jm - q.1) / 2 ^ Jm := fun y => by rw [pr]; field_simp
        rw [Set.mem_Ico, e1, e1]
        show _ ≤ ((c k : ℝ) + 1 / 2) / 2 ^ Jm ∧ ((c k : ℝ) + 1 / 2) / 2 ^ Jm < _ ↔ _
        rw [div_le_div_iff_of_pos_right hp, div_lt_div_iff_of_pos_right hp]
        have z1 : ((K.ix q k : ℝ) * 2 ^ (Jm - q.1)) = ((qlo Jm q k : ℕ) : ℝ) := by unfold qlo; push_cast; rfl
        have z2 : ((K.ix q k + 1 : ℝ) * 2 ^ (Jm - q.1)) = ((qhi Jm q k : ℕ) : ℝ) := by unfold qhi; push_cast; rfl
        rw [z1, z2]
        constructor
        · rintro ⟨a, b⟩
          constructor
          · by_contra hc; have : ((c k + 1 : ℕ) : ℝ) ≤ qlo Jm q k := Nat.cast_le.2 (by omega); push_cast at this; linarith
          · by_contra hc; have : ((qhi Jm q k : ℕ) : ℝ) ≤ c k := Nat.cast_le.2 (by omega); linarith
        · rintro ⟨a, b⟩
          have a' : ((qlo Jm q k : ℕ) : ℝ) ≤ c k := Nat.cast_le.2 a
          have b' : ((c k + 1 : ℕ) : ℝ) ≤ qhi Jm q k := Nat.cast_le.2 b
          push_cast at b'; constructor <;> linarith
      constructor
      · intro hh k; exact (e k).1 (hh k (Set.mem_univ _))
      · intro hh k _; exact (e k).2 (hh k)
    obtain ⟨q, ⟨h1, h2⟩, h3⟩ := h.un x hx
    exact ⟨q, ⟨h1, (key q h1).1 h2⟩, fun q' hq' => h3 q' ⟨hq'.1, (key q' hq'.1).2 hq'.2⟩⟩
/-- the cubes as boxes -/
def Vq (Q : Box) (cP : ℝ) (qP m Jm n : ℕ) (θ : ℝ) (q : Dq) : Box := (Gθ Q cP qP m Jm n θ).bx ⟨Q.ph.o, false, false, false⟩ (qs Jm m q) (qlo Jm q) (qhi Jm q)
/-- distance of two mesh planes -/
theorem pm_d {lo hi a m : ℝ} {M : ℕ} {κ : ℝ} (hM : 2 ≤ M) (κ0 : 0 ≤ κ) (h1 : |(a - lo) - m| ≤ κ) (h2 : |(hi - (a + ((M - 2 : ℕ) : ℝ) * m)) - m| ≤ κ) {x y : ℕ} (hxy : x < y) (hy : y ≤ M) (hn : x = 0 → y ≠ M) :
    |(pm lo hi a m M y - pm lo hi a m M x) - ((y - x : ℕ) : ℝ) * m| ≤ κ ∧ (x ≠ 0 → y ≠ M → pm lo hi a m M y - pm lo hi a m M x = ((y - x : ℕ) : ℝ) * m) := by
  have py : 0 < y := by omega
  have ey : ((y - 1 : ℕ) : ℝ) = (y : ℝ) - 1 := by rw [Nat.cast_sub py]; simp
  have ed : ((y - x : ℕ) : ℝ) = (y : ℝ) - x := Nat.cast_sub hxy.le
  have eM : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by rw [Nat.cast_sub hM]; simp
  rw [eM] at h2
  unfold pm
  rw [if_neg (by omega : ¬ y = 0)]
  by_cases hx : x = 0
  · have yM := hn hx
    subst hx
    rw [if_pos (show y < M by omega), if_pos rfl]
    refine ⟨?_, fun h => absurd rfl h⟩
    rw [ey, ed]; push_cast
    rwa [show a + ((y:ℝ) - 1) * m - lo - ((y:ℝ) - 0) * m = a - lo - m by ring]
  · have ex : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [if_neg hx, if_pos (show x < M by omega)]
    by_cases yM : y = M
    · subst yM
      rw [if_neg (lt_irrefl _)]
      refine ⟨?_, fun _ h => absurd rfl h⟩
      rw [ex, ed, show hi - (a + ((x:ℝ) - 1) * m) - ((y:ℝ) - x) * m = hi - (a + ((y:ℝ) - 2) * m) - m by ring]; exact h2
    · rw [if_pos (show y < M by omega), ex, ey, ed]
      have : a + ((y:ℝ) - 1) * m - (a + ((x:ℝ) - 1) * m) = ((y:ℝ) - x) * m := by ring
      exact ⟨by rw [this, sub_self, abs_zero]; exact κ0, fun _ _ => this⟩
section
variable {I : Finset Dq} (h : Hm Q k cP qP m Jm n) (hθ : θ ∈ Set.Ico 0 cP) (hI : Fc3 I Jm) {q : Dq} (hq : q ∈ I)
include h hθ hI hq
theorem sides : ((Vq Q cP qP m Jm n θ q).OnLattice) ∧ |((Vq Q cP qP m Jm n θ q).L1 : ℝ) - qs Jm m q| ≤ κG k cP Jm ∧ |((Vq Q cP qP m Jm n θ q).L2 : ℝ) - qs Jm m q| ≤ κG k cP Jm ∧ |(Vq Q cP qP m Jm n θ q).len - qs Jm m q| ≤ κG k cP Jm ∧
    ((∀ k, qlo Jm q k ≠ 0 ∧ qhi Jm q k ≠ 2 ^ Jm) → ((Vq Q cP qP m Jm n θ q).L1 : ℝ) = qs Jm m q ∧ ((Vq Q cP qP m Jm n θ q).L2 : ℝ) = qs Jm m q ∧ (Vq Q cP qP m Jm n θ q).len = qs Jm m q) := by
  have S := h.sh hθ
  have F := hI.fam
  have l := F.lt q hq
  have G := h.ok hθ
  have B := bx_x (ph := ⟨Q.ph.o, false, false, false⟩) (s := qs Jm m q) G l
  have cp : ∀ k, ((qhi Jm q k - qlo Jm q k : ℕ) : ℝ) * m = qs Jm m q := fun k => by
    unfold qhi qlo qs; rw [← Nat.sub_mul, Nat.add_sub_cancel_left, one_mul]; push_cast; ring
  have nb : ∀ k, qlo Jm q k = 0 → qhi Jm q k ≠ 2 ^ Jm := fun k h1 h2 => by
    have a := hI.j q hq
    have p : 0 < 2 ^ (Jm - q.1) := by positivity
    unfold qlo at h1; unfold qhi at h2
    have : K.ix q k = 0 := by rcases Nat.mul_eq_zero.1 h1 with h | h; exacts [h, absurd h p.ne']
    rw [this, zero_add, one_mul] at h2
    have := Nat.pow_right_injective (le_refl 2) h2; omega
  have ex : ∀ i, (Gθ Q cP qP m Jm n θ).X 0 (i * (Gθ Q cP qP m Jm n θ).R) = pm Q.x1 (Q.x1 + Q.L1) (aX Q.ph.o.1 (b₀ * qP) Q.x1 Q.L1 m (2 ^ Jm)) m (2 ^ Jm) i := fun i => by unfold Gθ; rw [GG_x, if_pos rfl]
  have ey : ∀ i, (Gθ Q cP qP m Jm n θ).X 1 (i * (Gθ Q cP qP m Jm n θ).R) = pm Q.x2 (Q.x2 + Q.L2) (aX Q.ph.o.2 (b₀ * qP) Q.x2 Q.L2 m (2 ^ Jm)) m (2 ^ Jm) i := fun i => by unfold Gθ; rw [GG_x, if_neg (by decide)]
  have et : ∀ i, (Gθ Q cP qP m Jm n θ).T (i * (Gθ Q cP qP m Jm n θ).R) = pm Q.t0 Q.t1 (aT θ cP Q.t0 Q.len m (2 ^ Jm)) m (2 ^ Jm) i := fun i => by unfold Gθ; rw [GG_t]
  have c1 : ((Q.x1 + Q.L1 : ℤ) : ℝ) = (Q.x1 : ℝ) + Q.L1 := by push_cast; rfl
  have c2 : ((Q.x2 + Q.L2 : ℤ) : ℝ) = (Q.x2 : ℝ) + Q.L2 := by push_cast; rfl
  have b1 := B.1; rw [ex] at b1
  have b2 := B.2.1; rw [ey] at b2
  have b3 := B.2.2.1; rw [et, et] at b3
  have x1 : (Vq Q cP qP m Jm n θ q).x1 = pm Q.x1 (Q.x1 + Q.L1) (aX Q.ph.o.1 (b₀ * qP) Q.x1 Q.L1 m (2 ^ Jm)) m (2 ^ Jm) (qlo Jm q 0) := ex _
  have x2 : (Vq Q cP qP m Jm n θ q).x2 = pm Q.x2 (Q.x2 + Q.L2) (aX Q.ph.o.2 (b₀ * qP) Q.x2 Q.L2 m (2 ^ Jm)) m (2 ^ Jm) (qlo Jm q 1) := ey _
  have b1 : (Vq Q cP qP m Jm n θ q).x1 + (Vq Q cP qP m Jm n θ q).L1 = _ := b1
  have b2 : (Vq Q cP qP m Jm n θ q).x2 + (Vq Q cP qP m Jm n θ q).L2 = _ := b2
  have b3 : (Vq Q cP qP m Jm n θ q).len = _ := b3
  have pc := fun (lo hi a : ℤ) i => pm_cast lo hi a m (2 ^ Jm) i
  have D1 := pm_d (lo := (Q.x1 : ℝ)) (hi := (Q.x1 : ℝ) + Q.L1) S.M2 S.κ0 S.x1.1 S.x1.2 (l 0).1 (l 0).2 (nb 0)
  have D2 := pm_d (lo := (Q.x2 : ℝ)) (hi := (Q.x2 : ℝ) + Q.L2) S.M2 S.κ0 S.x2.1 S.x2.2 (l 1).1 (l 1).2 (nb 1)
  have D3 := pm_d S.M2 S.κ0 S.tt.1 S.tt.2 (l 2).1 (l 2).2 (nb 2)
  have r1 : ((Vq Q cP qP m Jm n θ q).L1 : ℝ) = pm (Q.x1 : ℝ) ((Q.x1 : ℝ) + Q.L1) (aX Q.ph.o.1 (b₀ * qP) Q.x1 Q.L1 m (2 ^ Jm)) m (2 ^ Jm) (qhi Jm q 0) - pm (Q.x1 : ℝ) ((Q.x1 : ℝ) + Q.L1) (aX Q.ph.o.1 (b₀ * qP) Q.x1 Q.L1 m (2 ^ Jm)) m (2 ^ Jm) (qlo Jm q 0) := by
    have : ((Vq Q cP qP m Jm n θ q).L1 : ℤ) = _ - (Vq Q cP qP m Jm n θ q).x1 := eq_sub_of_add_eq' b1
    have := congrArg (Int.cast : ℤ → ℝ) this; rw [x1, Int.cast_sub, pc, pc, c1] at this; exact_mod_cast this
  have r2 : ((Vq Q cP qP m Jm n θ q).L2 : ℝ) = pm (Q.x2 : ℝ) ((Q.x2 : ℝ) + Q.L2) (aX Q.ph.o.2 (b₀ * qP) Q.x2 Q.L2 m (2 ^ Jm)) m (2 ^ Jm) (qhi Jm q 1) - pm (Q.x2 : ℝ) ((Q.x2 : ℝ) + Q.L2) (aX Q.ph.o.2 (b₀ * qP) Q.x2 Q.L2 m (2 ^ Jm)) m (2 ^ Jm) (qlo Jm q 1) := by
    have : ((Vq Q cP qP m Jm n θ q).L2 : ℤ) = _ - (Vq Q cP qP m Jm n θ q).x2 := eq_sub_of_add_eq' b2
    have := congrArg (Int.cast : ℤ → ℝ) this; rw [x2, Int.cast_sub, pc, pc, c2] at this; exact_mod_cast this
  rw [cp] at D1 D2 D3
  have dv : ∀ (o lo : ℤ) (L : ℕ) (a : ℤ), (b₀ : ℤ) ∣ lo - o → (b₀ : ℤ) ∣ L → (b₀ : ℤ) ∣ a - o → ∀ i, (b₀ : ℤ) ∣ pm lo (lo + L) a m (2 ^ Jm) i - o := fun o lo L a h1 h2 h3 i => by
    unfold pm; split_ifs
    · exact h1
    · have : a + ((i - 1 : ℕ) : ℤ) * m - o = (a - o) + ((i - 1 : ℕ) : ℤ) * m := by ring
      rw [this]; exact dvd_add h3 (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 S.bm) _)
    · rw [show lo + (L:ℤ) - o = (lo - o) + L by ring]; exact dvd_add h1 h2
  have d1 := dv Q.ph.o.1 Q.x1 Q.L1 _ S.o1 (Int.natCast_dvd_natCast.2 S.o3) S.c1
  have d2 := dv Q.ph.o.2 Q.x2 Q.L2 _ S.o2 (Int.natCast_dvd_natCast.2 S.o4) S.c2
  refine ⟨⟨by rw [x1]; exact d1 _, by rw [x2]; exact d2 _, ?_, ?_⟩, by rw [r1]; exact D1.1, by rw [r2]; exact D2.1, by rw [b3]; exact D3.1, fun hh => ⟨by rw [r1]; exact D1.2 (hh 0).1 (hh 0).2, by rw [r2]; exact D2.2 (hh 1).1 (hh 1).2, by rw [b3]; exact D3.2 (hh 2).1 (hh 2).2⟩⟩
  · refine Int.natCast_dvd_natCast.1 ?_
    rw [eq_sub_of_add_eq' b1, x1]; have := dvd_sub (d1 (qhi Jm q 0)) (d1 (qlo Jm q 0)); rwa [sub_sub_sub_cancel_right] at this
  · refine Int.natCast_dvd_natCast.1 ?_
    rw [eq_sub_of_add_eq' b2, x2]; have := dvd_sub (d2 (qhi Jm q 1)) (d2 (qlo Jm q 1)); rwa [sub_sub_sub_cancel_right] at this
end
end FH.QF
#print axioms FH.QF.Fc3.fam
#print axioms FH.QF.sides
