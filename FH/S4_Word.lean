/-
FH.S4_Word (checker S4): palette words with prescribed excess `δ` over density one on every elementary tile of the cube `QQ i n e`: counts, parity, mobility on all temporal tiles.
Two excesses: `δ = q` everywhere, and the same with `+g`, `-g` on two sibling tiles. No axioms, no `sorry`.
-/
import FH.R4_CubeB
import FH.X_D17
noncomputable section
namespace FH.S4
open FH FH.DR FH.X FH.R4 FH.Fin
variable (i n e : ℕ)
open Classical in
def sw (δ : ℕ × ℕ → ℤ) : Word := fun x =>
  if h : ∃ k : ℕ × ℕ, k.1 < 2 ^ (n + e) ∧ k.2 < 2 ^ (n + e) ∧ x ∈ (⟨.tlo, n + e, k.1, k.2⟩ : Tile).sites (QQ i n e) then
    pal2.tw ((⟨.tlo, n + e, h.choose.1, h.choose.2⟩ : Tile).sites (QQ i n e)) (((⟨.tlo, n + e, h.choose.1, h.choose.2⟩ : Tile).sites (QQ i n e)).card + δ h.choose) 0 x
  else .c
variable {i n e}
theorem h256 : 256 ∣ LL i n e := ⟨2 ^ i * 2 ^ (n + e), by unfold LL gB; ring⟩
theorem sw_on (δ : ℕ × ℕ → ℤ) {T : Tile} (hT : T.f.temporal = true) (hj : T.j = n + e) (h1 : T.k1 < 2 ^ (n + e)) (h2 : T.k2 < 2 ^ (n + e)) {x : Site}
    (hx : x ∈ T.sites (QQ i n e)) : sw i n e δ x = pal2.tw (T.sites (QQ i n e)) ((T.sites (QQ i n e)).card + δ (T.k1, T.k2)) 0 x := by
  rw [sites_face _ T hT] at hx ⊢
  rw [hj] at hx ⊢
  have hex : ∃ k : ℕ × ℕ, k.1 < 2 ^ (n + e) ∧ k.2 < 2 ^ (n + e) ∧ x ∈ (⟨.tlo, n + e, k.1, k.2⟩ : Tile).sites (QQ i n e) := ⟨(T.k1, T.k2), h1, h2, hx⟩
  unfold sw
  rw [dif_pos hex]
  have hc := hex.choose_spec
  have hr := FH.DR.mem_sites.1 hx
  obtain ⟨k1, -, k2, -, -, hu⟩ := tile_partition (ex_lattice (LL_pos i n e) h256) .tlo (n + e) _ (site_root .tlo rfl x hr.1)
  have u1 := hu _ _ hr.2
  have u2 := hu _ _ (FH.DR.mem_sites.1 hc.2.2).2
  have e0 : hex.choose = (T.k1, T.k2) := Prod.ext (u2.1.trans u1.1.symm) (u2.2.trans u1.2.symm)
  rw [e0]
/-- an elementary temporal tile is a square of side `𝖡` -/
theorem elem_sites {T : Tile} (hT : T.f.temporal = true) (hj : T.j = n + e) (h1 : T.k1 < 2 ^ (n + e)) (h2 : T.k2 < 2 ^ (n + e)) :
    T.sites (QQ i n e) = Finset.Ico ((gB i : ℤ) * T.k1) ((gB i : ℤ) * T.k1 + (gB i : ℕ)) ×ˢ Finset.Ico ((gB i : ℤ) * T.k2) ((gB i : ℤ) * T.k2 + (gB i : ℕ)) := by
  rw [ex_sites (LL_pos i n e) h256 T hT (by rw [hj]; exact h1) (by rw [hj]; exact h2), hj]
  have key : ∀ k, k ≤ 2 ^ (n + e) → xplane 0 false 0 (0 + (LL i n e : ℕ)) (n + e) k = (gB i : ℤ) * k := fun k hk => by
    have := xpl 0 (dvd_zero _) (2 ^ i) (n + e) (n + e) k le_rfl hk
    rw [show (256 * 2 ^ i * 2 ^ (n + e) : ℕ) = LL i n e from rfl, Nat.sub_self, pow_zero, mul_one, show 256 * 2 ^ i = gB i from rfl] at this
    rw [this, zero_add]
  rw [key _ h1.le, key _ h2.le, key _ h1, key _ h2]; push_cast; simp only [mul_add, mul_one]
theorem sw_elem {δ : ℕ × ℕ → ℤ} (hδ : ∀ k, |(δ k : ℝ)| ≤ (gB i : ℝ) ^ 2 / 2) {T : Tile} (hT : T.f.temporal = true) (hj : T.j = n + e) (h1 : T.k1 < 2 ^ (n + e)) (h2 : T.k2 < 2 ^ (n + e)) :
    NP (QQ i n e) (sw i n e δ) T = (T.sites (QQ i n e)).card + δ (T.k1, T.k2) ∧ parity (T.sites (QQ i n e)) (sw i n e δ) = 0 ∧ Mobile (T.sites (QQ i n e)) (sw i n e δ) := by
  have hR := elem_sites (i := i) hT hj h1 h2
  have cd : ((T.sites (QQ i n e)).card : ℝ) = (gB i : ℝ) ^ 2 := by rw [hR, Finset.card_product, Int.card_Ico, Int.card_Ico]; simp; ring
  have key := pal2.tw_ok ((gB i : ℤ) * T.k1, (gB i : ℤ) * T.k2) (gB i) (gB i) ((T.sites (QQ i n e)).card + δ (T.k1, T.k2)) 0 (by have := gB_ge (i := i); omega) (by have := gB_ge (i := i); omega)
  dsimp only at key
  rw [← hR] at key
  obtain ⟨k1, k2, k3⟩ := key (by push_cast; rw [add_sub_cancel_left, cd]; exact hδ _)
  have hc : ∀ x ∈ T.sites (QQ i n e), sw i n e δ x = _ := fun x hx => sw_on (i := i) δ hT hj h1 h2 hx
  refine ⟨?_, ?_, mobile_congr' hc k3⟩
  · unfold NP; conv_rhs => rw [← k1]
    exact Finset.sum_congr rfl fun x hx => by rw [hc x hx]
  · conv_rhs => rw [← k2]
    exact Finset.sum_congr rfl fun x hx => by rw [hc x hx]
theorem gsum_kids {A : Type*} [AddCommMonoid A] (φ : Site → A) (f : Face) (j : ℕ) (k : ℕ × ℕ) :
    ∑ x ∈ (⟨f, j, k.1, k.2⟩ : Tile).sites (QQ i n e), φ x = ∑ c, ∑ x ∈ (⟨f, j + 1, (kid k c).1, (kid k c).2⟩ : Tile).sites (QQ i n e), φ x := by
  simp only [Tile.sites, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => kids_ind (ex_lattice (LL_pos i n e) h256) f j k _ _
/-- excess, parity, mobility on every temporal tile -/
theorem sw_all {δ : ℕ × ℕ → ℤ} (hδ : ∀ k, |(δ k : ℝ)| ≤ (gB i : ℝ) ^ 2 / 2) {σ : ℕ → ℕ × ℕ → ℝ} (s0 : ∀ k, σ (n + e) k = δ k)
    (s1 : ∀ j < n + e, ∀ k, σ j k = ∑ c, σ (j + 1) (kid k c)) : ∀ (d j : ℕ) (f : Face) (k : ℕ × ℕ), f.temporal = true → j + d = n + e → k.1 < 2 ^ j → k.2 < 2 ^ j →
    ((NP (QQ i n e) (sw i n e δ) ⟨f, j, k.1, k.2⟩ : ℝ) - ((⟨f, j, k.1, k.2⟩ : Tile).sites (QQ i n e)).card = σ j k) ∧
    parity ((⟨f, j, k.1, k.2⟩ : Tile).sites (QQ i n e)) (sw i n e δ) = 0 ∧ Mobile ((⟨f, j, k.1, k.2⟩ : Tile).sites (QQ i n e)) (sw i n e δ) := by
  intro d
  induction d with
  | zero =>
    intro j f k hf hj h1 h2
    obtain rfl : j = n + e := by omega
    obtain ⟨a, b, c⟩ := sw_elem (T := ⟨f, n + e, k.1, k.2⟩) hδ hf rfl h1 h2
    refine ⟨?_, b, c⟩
    rw [a, s0]; push_cast; ring
  | succ d ih =>
    intro j f k hf hj h1 h2
    have hk := fun c => ih (j + 1) f (kid k c) hf (by omega) (kid_lt h1 h2 c).1 (kid_lt h1 h2 c).2
    refine ⟨?_, ?_, ?_⟩
    · have a1 : ∀ T : Tile, (NP (QQ i n e) (sw i n e δ) T : ℝ) - (T.sites (QQ i n e)).card = ∑ x ∈ T.sites (QQ i n e), (((sw i n e δ x).n : ℝ) - 1) := fun T => by simp [NP, count]
      rw [a1, gsum_kids, s1 j (by omega)]
      exact Finset.sum_congr rfl fun c _ => by rw [← a1]; exact (hk c).1
    · unfold parity; rw [gsum_kids]; exact Finset.sum_eq_zero fun c _ => (hk c).2.1
    · refine mobile_mono (fun x hx => ?_) (hk 0).2.2
      obtain ⟨m1, m2⟩ := FH.DR.mem_sites.1 hx
      refine FH.DR.mem_sites.2 ⟨m1, ?_⟩
      rw [(kids_partition (ex_lattice (LL_pos i n e) h256) f j k).1]
      exact Set.mem_iUnion.2 ⟨0, m2⟩

/-- the excess `q` everywhere, `+g` and `-g` on the tiles `(0,0)`, `(1,0)` -/
def dl (q g : ℤ) (k : ℕ × ℕ) : ℤ := q + (if k = (0, 0) then g else 0) - (if k = (1, 0) then g else 0)
def sg (J : ℕ) (q g : ℤ) (j : ℕ) (k : ℕ × ℕ) : ℝ := if j = J then dl q g k else q * 4 ^ (J - j)
theorem sg_kids (J : ℕ) (q g : ℤ) : ∀ j < J, ∀ k, sg J q g j k = ∑ c, sg J q g (j + 1) (kid k c) := by
  intro j hj k
  unfold sg; rw [if_neg hj.ne]
  by_cases h : j + 1 = J
  · simp only [if_pos h]
    rw [← h, show j + 1 - j = 1 by omega, Fin.sum_univ_four]
    obtain ⟨a, b⟩ := k
    by_cases ha : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := ha; simp [dl, kid]; ring
    · have x : ∀ c : Fin 4, dl q g (kid (a, b) c) = q := fun c => by
        have := c.2
        have h1 : kid (a, b) c ≠ (0, 0) := fun hh => by simp only [kid, Prod.mk.injEq] at hh; omega
        have h2 : kid (a, b) c ≠ (1, 0) := fun hh => by simp only [kid, Prod.mk.injEq] at hh; omega
        simp [dl, h1, h2]
      simp only [x]; ring
  · simp only [if_neg h, Fin.sum_const, smul_eq_mul]
    rw [show J - j = (J - (j + 1)) + 1 by omega, pow_succ]; push_cast; ring
/-- **the word** `w_{q,g}` -/
def wq (i n e : ℕ) (q g : ℤ) : Word := sw i n e (dl q g)
structure Sz (i : ℕ) (q g : ℤ) : Prop where
  h : |(q : ℝ)| + |(g : ℝ)| ≤ (gB i : ℝ) ^ 2 / 2
theorem dl_le (q g : ℤ) (k : ℕ × ℕ) : |(dl q g k : ℝ)| ≤ |(q : ℝ)| + |(g : ℝ)| := by
  have := abs_add_le (q : ℝ) g
  have h2 := abs_sub (q : ℝ) g
  have h3 := abs_nonneg (g : ℝ)
  unfold dl; split_ifs with a b b
  · rw [a] at b; simp at b
  · push_cast; simpa using this
  · push_cast; simpa using h2
  · push_cast; simpa using h3
theorem wq_all {q g : ℤ} (hz : Sz i q g) {T : Tile} (hT : T ∈ allTiles (gB i) (QQ i n e)) (hf : T.f.temporal = true) :
    ((NP (QQ i n e) (wq i n e q g) T : ℝ) - (T.sites (QQ i n e)).card = sg (n + e) q g T.j (T.k1, T.k2)) ∧ parity (T.sites (QQ i n e)) (wq i n e q g) = 0 ∧ Mobile (T.sites (QQ i n e)) (wq i n e q g) := by
  obtain ⟨h1, h2⟩ := mem_allTiles hT
  have h3 := (mem_tilesAt_D.1 h2).2
  rw [ll_Q] at h1
  exact sw_all (fun k => (dl_le q g k).trans hz.h) (σ := sg (n + e) q g) (fun k => by simp [sg]) (sg_kids _ q g) (n + e - T.j) T.j T.f (T.k1, T.k2) hf (by omega) h3.1 h3.2
/-- the same on the tiles of a cell -/
theorem wq_cel {q g : ℤ} (hz : Sz i q g) {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) (hf : T.f.temporal = true) :
    ((NP (cel i n k) (wq i n e q g) T : ℝ) - (T.sites (cel i n k)).card = sg (n + e) q g (T.j + e) (k.a * 2 ^ T.j + T.k1, k.b * 2 ^ T.j + T.k2)) ∧
      parity (T.sites (cel i n k)) (wq i n e q g) = 0 ∧ Mobile (T.sites (cel i n k)) (wq i n e q g) := by
  obtain ⟨h1, h2, h3⟩ := tl hT
  have := wq_all hz (em_mem hk hT) (show (em e k T).f.temporal = true from hf)
  unfold NP at this ⊢
  rw [em_sites hk h1 h2 h3 hf] at this
  have e1 : k.k1 T.f = k.a := by cases hh : T.f <;> rw [hh] at hf <;> simp [Face.temporal] at hf <;> rfl
  have e2 : k.k2 T.f = k.b := by cases hh : T.f <;> rw [hh] at hf <;> simp [Face.temporal] at hf <;> rfl
  rw [show (R4.em e k T).j = T.j + e from rfl, show (R4.em e k T).k1 = k.a * 2 ^ T.j + T.k1 by rw [← e1]; rfl, show (R4.em e k T).k2 = k.b * 2 ^ T.j + T.k2 by rw [← e2]; rfl] at this
  exact this
theorem wid (k : Ix) {T : Tile} (hj : T.j ≤ n) : T.width (cel i n k) = gB i * 2 ^ (n - T.j) := by
  have h2 : (2 : ℝ) ^ n = 2 ^ (n - T.j) * 2 ^ T.j := by rw [← pow_add]; congr 1; omega
  unfold Tile.width cel hh; push_cast; rw [h2]; field_simp
theorem wid2 (k : Ix) {T : Tile} (hj : T.j ≤ n) : T.width (cel i n k) ^ 2 = (gB i : ℝ) ^ 2 * 4 ^ (n - T.j) := by
  rw [wid k hj, mul_pow, ← pow_mul, mul_comm (n - T.j) 2, pow_mul]; norm_num
/-- exact anchor of the word `w_{q,0}` -/
theorem wq0 {q : ℤ} (hz : Sz i q 0) {k : Ix} (hk : k.Ok e) {T : Tile} (hT : T ∈ allTiles (gB i) (cel i n k)) (hf : T.f.temporal = true) :
    (NP (cel i n k) (wq i n e q 0) T : ℝ) - (T.sites (cel i n k)).card = q / (gB i : ℝ) ^ 2 * T.width (cel i n k) ^ 2 := by
  have g0 : (gB i : ℝ) ≠ 0 := by have := gB_pos i; positivity
  have h1 := (tl hT).1
  rw [(wq_cel hz hk hT hf).1, wid2 k h1]
  unfold sg dl; split_ifs with a
  all_goals first | (rw [show n - T.j = 0 by omega]; push_cast; field_simp; simp) | (rw [show n + e - (T.j + e) = n - T.j by omega]; field_simp)
#print axioms wq0
#print axioms wq_cel
end FH.S4
