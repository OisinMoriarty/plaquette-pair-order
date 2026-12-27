/-
V84S_Grid. Lexicographic ordered traces with idle slots equal the ordered
traces of V84T in the occupied slots; they are continuous off coincidences.
Bins on the circle whose left endpoints tend to the time itself.
-/
import FH.V84Z_Lex

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
noncomputable section
namespace FH.V84S
open FH.V84T FH.V84Z Function
variable {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ} {m k : ℕ}

theorem prodz_drop (hY : Herm Y) (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ) (q : Fin m → Prop) [DecidablePred q]
    (h : ∀ i, ¬ q i → A i = 1) (l : List (Fin m)) :
    prodz Y (l.map fun i => (A i, t i)) = prodz Y ((l.filter q).map fun i => (A i, t i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : q i
    · rw [List.filter_cons_of_pos (by simpa using hi)]
      simp only [prodz, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
    · rw [List.filter_cons_of_neg (by simpa using hi), ← ih]
      simp [prodz, h i hi, hz_one hY]

theorem perm_list (σ : Equiv.Perm (Fin m)) : (List.ofFn σ).Perm (List.finRange m) := by
  rw [List.ofFn_eq_map]; exact Equiv.Perm.map_finRange_perm _

/-- **Idle slots may be deleted, occupied ones renamed.** -/
theorem lord_sub (hY : Herm Y) (β : ℝ) {A : Fin m → Matrix n n ℂ} {t : Fin m → ℝ} {ι : Fin k → Fin m}
    (hi : Injective ι) (hA : ∀ i, i ∉ Set.range ι → A i = 1) (ht : Injective (t ∘ ι)) :
    lord β Y A t = tord β Y (A ∘ ι) (t ∘ ι) := by
  classical
  rw [← lord_tord β Y (A ∘ ι) ht]
  have e1 : lord β Y A t = (gexp β Y * prodz Y (((List.ofFn (srt t)).filter
      (· ∈ Set.range ι)).map fun i => (A i, t i))).trace := by
    rw [← prodz_drop hY A t (· ∈ Set.range ι) hA, List.map_ofFn]; rfl
  have e2 : lord β Y (A ∘ ι) (t ∘ ι) = (gexp β Y * prodz Y (((List.ofFn (srt (t ∘ ι))).map ι).map
      fun i => (A i, t i))).trace := by
    rw [List.map_ofFn, List.map_ofFn]; rfl
  rw [e1, e2]
  congr 4
  haveI : IsAntisymm (Fin m) fun i j => key t i < key t j :=
    ⟨fun a b h1 h2 => absurd (h1.trans h2) (lt_irrefl _)⟩
  refine List.eq_of_perm_of_sorted (r := fun i j => key t i < key t j) ?_ ((sorted_list t).filter _) ?_
  · refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun a => ?_
    · exact ((perm_list _).nodup_iff.mpr (List.nodup_finRange m)).filter _
    · exact ((perm_list _).nodup_iff.mpr (List.nodup_finRange k)).map hi
    · simp only [List.mem_filter, (perm_list _).mem_iff, List.mem_finRange, List.mem_map, true_and,
        decide_eq_true_eq, Set.mem_range]
  · refine List.pairwise_map.mpr ((sorted_list (t ∘ ι)).imp fun {a b} h => ?_)
    rw [key_lt] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact absurd (ht h.1) h.2.ne

/-- continuity off coincidences -/
theorem lord_tendsto (hY : Herm Y) (β : ℝ) (A : Fin m → Matrix n n ℂ) {t : Fin m → ℝ} (ht : Injective t)
    {ι : Type*} {l : Filter ι} {s : ι → Fin m → ℝ} (hs : ∀ i, Tendsto (fun j => s j i) l (𝓝 (t i))) :
    Tendsto (fun j => lord β Y A (s j)) l (𝓝 (lord β Y A t)) := by
  have ha : StrictAnti (t ∘ srt t) := fun i j hij => by
    rcases key_lt.mp (srt_mono t hij) with h | h
    · exact h
    · exact absurd (ht h.1) h.2.ne
  have h1 : ∀ᶠ j in l, StrictMono (key (s j) ∘ srt t) := by
    have : ∀ᶠ j in l, ∀ a b : Fin m, a < b → s j (srt t b) < s j (srt t a) :=
      eventually_all.mpr fun a => eventually_all.mpr fun b => by
        by_cases hab : a < b
        · exact ((hs _).eventually_lt (hs _) (ha hab)).mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h => (hab h).elim
    exact this.mono fun j h a b hab => key_lt.mpr (Or.inl (h a b hab))
  have h2 := (word_continuous hY β A (srt t)).tendsto t |>.comp (tendsto_pi_nhds.mpr hs)
  exact h2.congr' (h1.mono fun j h => (lord_eq β Y A _ h).symm)

/-! ### bins -/

/-- index of the bin of x ∈ (0,J], from 0 -/
def ix (J : ℝ) (m : ℕ) (x : ℝ) : ℕ := ⌈x * m / J⌉₊ - 1
/-- left endpoint of bin k -/
def lft (J : ℝ) (m k : ℕ) : ℝ := k * J / m
def bin (J : ℝ) (m : ℕ) (k : Fin m) : Set ℝ := {x | x ∈ Set.Ioc 0 J ∧ ix J m x = k}

theorem ix_lt {J x : ℝ} (hJ : 0 < J) {m : ℕ} (hm : 0 < m) (hx : x ∈ Set.Ioc 0 J) : ix J m x < m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : ⌈x * m / J⌉₊ ≤ m := Nat.ceil_le.mpr (by
    rw [div_le_iff₀ hJ, mul_comm]; exact mul_le_mul_of_nonneg_left hx.2 hm'.le)
  unfold ix; omega

theorem lft_near {J x : ℝ} (hJ : 0 < J) {m : ℕ} (hm : 0 < m) (hx : 0 < x) :
    lft J m (ix J m x) < x ∧ x ≤ lft J m (ix J m x) + J / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp : 0 < x * m / J := by positivity
  have h1 := Nat.ceil_lt_add_one hp.le
  have h2 := Nat.le_ceil (x * m / J)
  have h0 : 0 < ⌈x * m / J⌉₊ := Nat.ceil_pos.mpr hp
  have e : ((ix J m x : ℕ) : ℝ) = ⌈x * m / J⌉₊ - 1 := by
    unfold ix; rw [Nat.cast_sub h0]; simp
  unfold lft
  rw [e]
  constructor
  · rw [div_lt_iff₀ hm']
    have : (⌈x * m / J⌉₊ : ℝ) - 1 < x * m / J := by linarith
    calc _ < x * m / J * J := mul_lt_mul_of_pos_right this hJ
      _ = _ := by field_simp
  · have h3 : x * m ≤ ⌈x * m / J⌉₊ * J := (div_le_iff₀ hJ).mp h2
    rw [← add_div, le_div_iff₀ hm']
    linarith

theorem lft_tendsto {J x : ℝ} (hJ : 0 < J) (hx : 0 < x) :
    Tendsto (fun m : ℕ => lft J m (ix J m x)) atTop (𝓝 x) := by
  have h0 : Tendsto (fun m : ℕ => x - J / m) atTop (𝓝 x) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat J).const_sub x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    linarith [(lft_near hJ hm hx).2]
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact (lft_near hJ hm hx).1.le

theorem ix_meas (J : ℝ) (m : ℕ) : Measurable (ix J m) := by
  have : Measurable fun x : ℝ => ⌈x * m / J⌉₊ := (Nat.ceil_mono (R := ℝ)).measurable.comp ((measurable_id.mul_const _).div_const _)
  exact (measurable_from_top (f := fun k : ℕ => k - 1)).comp this

theorem bin_meas (J : ℝ) (m : ℕ) (k : Fin m) : MeasurableSet (bin J m k) :=
  measurableSet_Ioc.inter ((ix_meas J m) (measurableSet_singleton _))

end FH.V84S
#print axioms FH.V84S.lord_sub
#print axioms FH.V84S.lord_tendsto
#print axioms FH.V84S.lft_tendsto
