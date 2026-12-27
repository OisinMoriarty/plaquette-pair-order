/-
FH.Q_Port: **standard ports on the internal lateral faces of the eight children** (Definition D.5). Given the integer flux `fn` and the parity bit `bt` of every elementary tile, the crossing moves are the exchanges `portLetters`,
all on ONE bond of the tile (the one at its lower corner), each in its own palette slot: slot `2r` for faces normal to axis 1, `2r+1` for axis 2, so that two actions at one site are never in the same slot. The children then
carry the ports `F` and `-F`. No axioms, no `sorry`.
-/
import FH.Q_Inh
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
/-- lateral internal faces: axis, position on the other axis, time layer -/
abbrev LE := Fin 2 × Fin 2 × Fin 2
/-- elementary tiles of the lateral internal faces -/
abbrev TI (n : ℕ) := LE × Fin n × Fin n
/-- integer fluxes and parity bits of the elementary tiles -/
structure PD where
  J : ℕ
  fn : LE → ℕ × ℕ → ℤ
  bt : LE → ℕ × ℕ → Bool
namespace PD
variable (D : PD)
def lets (τ : TI (2 ^ D.J)) : List (Letter × Letter) := portLetters (D.fn τ.1 (τ.2.1, τ.2.2)) (D.bt τ.1 (τ.2.1, τ.2.2)) true
/-- the new crossings -/
abbrev K := Σ τ : TI (2 ^ D.J), Fin (D.lets τ).length
end PD
/-- the child on side `i` of the face -/
def cv (e : LE) (i : Fin 2) : V8 := if e.1 = 0 then (i, e.2.1, e.2.2) else (e.2.1, i, e.2.2)
def Fc (d i : Fin 2) : Face := if d = 0 then (if i = 0 then .x1hi else .x1lo) else (if i = 0 then .x2hi else .x2lo)
/-- One site in from the lower corner. This keeps an internal crossing off all four inherited spatial walls. -/
def cor (Q : Box) (J : ℕ) (τ : LE × ℕ) : ℤ := if τ.1.1 = 0 then xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (J + 1) (2 ^ J * τ.1.2.1 + τ.2) + 1 else xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (J + 1) (2 ^ J * τ.1.2.1 + τ.2) + 1
def site (Q : Box) (J : ℕ) (τ : LE × ℕ) (i : Fin 2) : Site := if τ.1.1 = 0 then (px Q 1 - 1 + i, cor Q J τ) else (cor Q J τ, py Q 1 - 1 + i)
def sw (i : Fin 2) (l : Letter × Letter) : Letter × Letter := if i = 0 then l else l.swap
def evT (Q : Box) (J : ℕ) (τ : LE × ℕ) (l : Letter × Letter) : FreeEvent := .move (site Q J τ 0) (decide (τ.1.1 = 0)) l.1 l.2 l.2 l.1
def actT (Q : Box) (J : ℕ) (τ : LE × ℕ) (l : Letter × Letter) (i : Fin 2) (t : ℝ) : Action :=
  ⟨t, ⟨site Q J τ i, (sw i l).1, (sw i l).2⟩, Fc τ.1.1 i, faceFoot (Fc τ.1.1 i) (site Q J τ i) t, .half⟩
/-- the elementary tiles have positive width -/
structure Wid (Q : Box) (J : ℕ) : Prop where
  x : ∀ k < 2 ^ (J + 1), xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (J + 1) k + 16 ≤ xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (J + 1) (k + 1)
  y : ∀ k < 2 ^ (J + 1), xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (J + 1) k + 16 ≤ xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (J + 1) (k + 1)
variable {Q : Box} {J : ℕ}
theorem ix_lt (p : Fin 2) {k : ℕ} (hk : k < 2 ^ J) : 2 ^ J * (p : ℕ) + k < 2 ^ (J + 1) := by
  have := Nat.mul_le_mul_left (2 ^ J) (fin2_le p); rw [pow_succ]; omega
/-- the corner lies in the interval of the child -/
theorem inner_y (h : Big Q) (hW : Wid Q J) {τ : LE × ℕ} (hd : τ.1.1 = 0) (hk : τ.2 < 2 ^ J) : py Q τ.1.2.1 < cor Q J τ ∧ cor Q J τ + 1 < py Q (τ.1.2.1 + 1) := by
  have H : Halving fun j k => (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k : ℝ) := halving_x _ _ _ _ h.lat.2.1 h.lat.2.2.2
  have e : ∀ j k, (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (1 + j) (2 ^ j * k) : ℝ) = xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) 1 k := fun j k => by
    induction j with
    | zero => simp
    | succ j ih => rw [← ih, pow_succ, ← H.even (1 + j) (2 ^ j * k)]; congr 2; ring
  have w := hW.y _ (ix_lt τ.1.2.1 hk)
  unfold cor; rw [if_pos hd]
  have e0 := e J τ.1.2.1; have e1 := e J (τ.1.2.1 + 1)
  have m1 := H.monotone (1 + J) (show 2 ^ J * (τ.1.2.1 : ℕ) ≤ 2 ^ J * τ.1.2.1 + τ.2 by omega)
  have m2 := H.monotone (1 + J) (show 2 ^ J * (τ.1.2.1 : ℕ) + τ.2 + 1 ≤ 2 ^ J * (τ.1.2.1 + 1) by rw [mul_add, mul_one]; omega)
  simp only at m1 m2
  rw [e0, Nat.add_comm 1 J] at m1; rw [e1, Nat.add_comm 1 J] at m2
  have m1 := Int.cast_le.1 m1
  have m2 := Int.cast_le.1 m2
  unfold py; omega
theorem cor_y (h : Big Q) (hW : Wid Q J) {τ : LE × ℕ} (hd : τ.1.1 = 0) (hk : τ.2 < 2 ^ J) : py Q τ.1.2.1 ≤ cor Q J τ ∧ cor Q J τ < py Q (τ.1.2.1 + 1) := by
  have := inner_y h hW hd hk
  omega
theorem inner_x (h : Big Q) (hW : Wid Q J) {τ : LE × ℕ} (hd : τ.1.1 = 1) (hk : τ.2 < 2 ^ J) : px Q τ.1.2.1 < cor Q J τ ∧ cor Q J τ + 1 < px Q (τ.1.2.1 + 1) := by
  have H : Halving fun j k => (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k : ℝ) := halving_x _ _ _ _ h.lat.1 h.lat.2.2.1
  have e : ∀ j k, (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (1 + j) (2 ^ j * k) : ℝ) = xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) 1 k := fun j k => by
    induction j with
    | zero => simp
    | succ j ih => rw [← ih, pow_succ, ← H.even (1 + j) (2 ^ j * k)]; congr 2; ring
  have w := hW.x _ (ix_lt τ.1.2.1 hk)
  unfold cor; rw [if_neg (by rw [hd]; decide)]
  have e0 := e J τ.1.2.1; have e1 := e J (τ.1.2.1 + 1)
  have m1 := H.monotone (1 + J) (show 2 ^ J * (τ.1.2.1 : ℕ) ≤ 2 ^ J * τ.1.2.1 + τ.2 by omega)
  have m2 := H.monotone (1 + J) (show 2 ^ J * (τ.1.2.1 : ℕ) + τ.2 + 1 ≤ 2 ^ J * (τ.1.2.1 + 1) by rw [mul_add, mul_one]; omega)
  simp only at m1 m2
  rw [e0, Nat.add_comm 1 J] at m1; rw [e1, Nat.add_comm 1 J] at m2
  have m1 := Int.cast_le.1 m1
  have m2 := Int.cast_le.1 m2
  unfold px; omega
theorem cor_x (h : Big Q) (hW : Wid Q J) {τ : LE × ℕ} (hd : τ.1.1 = 1) (hk : τ.2 < 2 ^ J) : px Q τ.1.2.1 ≤ cor Q J τ ∧ cor Q J τ < px Q (τ.1.2.1 + 1) := by
  have := inner_x h hW hd hk
  omega
/-- which child contains the site on side `i` -/
theorem site_ch (h : Big Q) (hW : Wid Q J) {τ : LE × ℕ} (hk : τ.2 < 2 ^ J) (i : Fin 2) (v : V8) (hc : v.2.2 = τ.1.2.2) : site Q J τ i ∈ (ch Q v).sites ↔ v = cv τ.1 i := by
  have a0 := h.x 0 (by norm_num); have a1 := h.x 1 (by norm_num); have b0 := h.y 0 (by norm_num); have b1 := h.y 1 (by norm_num)
  simp only [zero_add, one_add_one_eq_two] at a0 a1 b0 b1
  obtain ⟨⟨d, p, q⟩, k⟩ := τ
  obtain ⟨a, b, c⟩ := v
  simp only at hc hk; subst hc
  rw [mem_ch h]
  rcases f2 d with rfl | rfl
  · have := cor_y h hW (τ := ((0, p, c), k)) rfl hk
    simp only [site, cv, if_true, Prod.mk.injEq, and_true] at this ⊢
    rcases f2 a with rfl | rfl <;> rcases f2 b with rfl | rfl <;> rcases f2 p with rfl | rfl <;> rcases f2 i with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at this ⊢ <;> simp <;> omega
  · have := cor_x h hW (τ := ((1, p, c), k)) rfl hk
    simp only [site, cv, if_neg (show ¬ (1 : Fin 2) = 0 by decide), Prod.mk.injEq, and_true] at this ⊢
    rcases f2 a with rfl | rfl <;> rcases f2 b with rfl | rfl <;> rcases f2 p with rfl | rfl <;> rcases f2 i with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at this ⊢ <;> simp <;> omega
theorem nbr_site (τ : LE × ℕ) : nbr (site Q J τ 0) (decide (τ.1.1 = 0)) = site Q J τ 1 := by
  unfold nbr site
  rcases f2 τ.1.1 with h | h <;> rw [h] <;> simp
theorem cv_ne (e : LE) : cv e 0 ≠ cv e 1 := by
  unfold cv; split_ifs <;> simp
open Classical in
/-- **half-actions of a crossing on the children** -/
theorem hv1_ev (h : Big Q) (hW : Wid Q J) {τ : LE × ℕ} (hk : τ.2 < 2 ^ J) (l : Letter × Letter) {t : ℝ} (ht : pt Q τ.1.2.2 < t ∧ t < pt Q (τ.1.2.2 + 1)) (v : V8) :
    ((hv1 (ch Q v) (t, evT Q J τ l) : List Action) : Multiset Action) = ∑ i : Fin 2, if v = cv τ.1 i then {actT Q J τ l i t} else 0 := by
  have T0 := pt0 Q; have T1 := pt1 Q; have T2 := pt2 Q; have hl := Q.hlen
  have t2 : Q.t1 = Q.t0 + Q.len := rfl
  have cc : ∀ i, (cv τ.1 i).2.2 = τ.1.2.2 := fun i => by unfold cv; split_ifs <;> rfl
  have fe : (if decide (τ.1.1 = 0) = true then Face.x1hi else Face.x2hi) = Fc τ.1.1 0 ∧ (if decide (τ.1.1 = 0) = true then Face.x1lo else Face.x2lo) = Fc τ.1.1 1 := by
    unfold Fc; rcases f2 τ.1.1 with h | h <;> rw [h] <;> simp
  unfold hv1 evT
  dsimp only
  rw [nbr_site, ch_t0, ch_t1]
  by_cases hc : v.2.2 = τ.1.2.2
  · rw [hc, if_pos ht, Fin.sum_univ_two]
    have s0 := site_ch h hW hk 0 v hc; have s1 := site_ch h hW hk 1 v hc
    by_cases h0 : v = cv τ.1 0
    · have h1 : ¬ v = cv τ.1 1 := fun h1 => cv_ne τ.1 (h0.symm.trans h1)
      rw [if_pos ⟨s0.2 h0, fun h => h1 (s1.1 h)⟩, if_pos h0, if_neg h1, fe.1, add_zero]; rfl
    · by_cases h1 : v = cv τ.1 1
      · rw [if_neg fun h => h0 (s0.1 h.1), if_pos ⟨fun h => h0 (s0.1 h), s1.2 h1⟩, if_neg h0, if_pos h1, fe.2, zero_add]; rfl
      · rw [if_neg fun h => h0 (s0.1 h.1), if_neg fun h => h1 (s1.1 h.2), if_neg h0, if_neg h1]; rfl
  · have : ¬ (pt Q v.2.2 < t ∧ t < pt Q (v.2.2 + 1)) := by
      rcases f2 v.2.2 with h | h <;> rcases f2 τ.1.2.2 with h' | h' <;> rw [h, h'] at hc <;> rw [h'] at ht <;> rw [h] <;>
        simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at ht ⊢ <;> first | exact absurd rfl hc | (intro h3; linarith [h3.1, h3.2, ht.1, ht.2])
    rw [if_neg this, Finset.sum_eq_zero fun i _ => if_neg fun h => hc (by rw [h, cc])]; rfl
theorem cr_ev (h : Big Q) (hW : Wid Q J) {τ : LE × ℕ} (hk : τ.2 < 2 ^ J) (l : Letter × Letter) {t : ℝ} (ht : pt Q τ.1.2.2 < t ∧ t < pt Q (τ.1.2.2 + 1)) : Cr Finset.univ (ch Q) t (evT Q J τ l) := by
  classical
  intro v _ hin
  have a := hin.1 ⟨site Q J τ 0, l.1, l.2⟩ (by simp [evT, FreeEvent.units])
  have b := hin.1 ⟨nbr (site Q J τ 0) (decide (τ.1.1 = 0)), l.2, l.1⟩ (by simp [evT, FreeEvent.units])
  rw [nbr_site] at b
  have T0 := pt0 Q; have T1 := pt1 Q; have T2 := pt2 Q
  have hc : v.2.2 = τ.1.2.2 := by
    have h3 := hin.2; rw [ch_t0, ch_t1] at h3
    rcases f2 v.2.2 with h | h <;> rcases f2 τ.1.2.2 with h' | h' <;> rw [h, h'] <;> rw [h'] at ht <;> rw [h] at h3 <;>
      simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at ht h3 <;> (exfalso; linarith [h3.1, h3.2, ht.1, ht.2])
  exact cv_ne τ.1 (((site_ch h hW hk 0 v hc).1 a).symm.trans ((site_ch h hW hk 1 v hc).1 b))
theorem ok_ev (h : Big Q) (hW : Wid Q J) {τ : LE × ℕ} (hk : τ.2 < 2 ^ J) {F : ℤ} {π s : Bool} {l : Letter × Letter} (hl : l ∈ portLetters F π s) : (evT Q J τ l).ok Q.sites := by
  have D := (two h).D
  have cc : ∀ i, (cv τ.1 i).2.2 = τ.1.2.2 := fun i => by unfold cv; split_ifs <;> rfl
  have m : ∀ i, site Q J τ i ∈ Q.sites := fun i => (D.sub (cv τ.1 i) (Finset.mem_univ _)).1 ((site_ch h hW hk i _ (cc i)).2 rfl)
  refine ⟨m 0, by rw [nbr_site]; exact m 1, ?_⟩
  unfold portLetters at hl
  rcases List.mem_append.1 hl with h | h
  · have := (List.mem_replicate.1 h).2; split_ifs at this <;> rw [this] <;> decide
  · cases π <;> cases s <;> simp at h <;> rcases h with rfl | rfl <;> decide
/-- opposite side: the port `-F` -/
theorem swap_port (F : ℤ) (π s : Bool) : List.Perm ((portLetters F π s).map Prod.swap) (portLetters (-F) π (!s)) := by
  unfold portLetters
  rw [List.map_append, List.map_replicate, Int.natAbs_neg]
  refine List.Perm.append ?_ ?_
  · rcases eq_or_ne F 0 with rfl | hF
    · simp
    · by_cases h : 0 ≤ F
      · rw [if_pos h, if_neg (by omega)]; exact List.Perm.refl _
      · rw [if_neg h, if_pos (by omega)]; exact List.Perm.refl _
  · cases π <;> cases s <;> simp
def dnL (l : Letter × Letter) : ℤ := l.2.n - l.1.n
def dpL (l : Letter × Letter) : ZMod 2 := l.2.par - l.1.par
theorem port_dn (F : ℤ) (π s : Bool) : ((portLetters F π s).map dnL).sum = -F := by
  unfold portLetters
  rw [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate]
  have : ((if π = true then if s = true then [(Letter.s, Letter.e), (Letter.e, Letter.c)] else [(Letter.e, Letter.s), (Letter.c, Letter.e)] else []).map dnL).sum = 0 := by
    cases π <;> cases s <;> simp [dnL, Letter.n]
  rw [this, add_zero]
  split_ifs with h <;> simp [dnL, Letter.n] <;> omega
theorem port_dp (F : ℤ) (π s : Bool) : ((portLetters F π s).map dpL).sum = if π then 1 else 0 := by
  unfold portLetters
  rw [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate]
  have e : dpL (if 0 ≤ F then (Letter.c, Letter.e) else (Letter.e, Letter.c)) = 0 := by split_ifs <;> simp [dpL, Letter.par]
  rw [e, smul_zero, zero_add]
  cases π <;> cases s <;> simp [dpL, Letter.par]
theorem port_len (F : ℤ) (π s : Bool) : (portLetters F π s).length ≤ F.natAbs + 2 := by
  unfold portLetters
  rw [List.length_append, List.length_replicate]
  cases π <;> cases s <;> simp
end FH.QG
