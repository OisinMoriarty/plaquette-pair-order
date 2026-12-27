/-
Test 7 from the D.9 crowded-cell moment. A tile's excess can only come from crowded bins. Each such cut event is charged at most once per face at a fixed level.
-/
import FH.DT_Hits
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

open Classical
variable {m : ℕ} {hm : 0 < m} {P : Params} {h : THist} {y : Site × ℝ} {U : Tile} {o : Site}

def hotHits (P : Params) (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (h : THist) (U : Tile) : ℝ :=
  wsum h.2 fun e => tick (Hits m hm y U e ∧ hot P m h e)

theorem hh_nn : 0 ≤ hotHits P m hm y h U :=
  List.sum_nonneg fun _ hx => by obtain ⟨e,_,rfl⟩ := List.mem_map.1 hx; exact tick_nn _

theorem cool_bound (hd : b₀ ∣ m) (reg : RegT m (0,0) h) (thr : 0 ≤ threshold P m)
    (hr : 1024 ≤ U.width (cutBox m hm y)) (hk : U.k1 < 2^U.j) :
    wsum h.2 (fun e => tick (Hits m hm y U e ∧ ¬ hot P m h e)) ≤
      P.C₀ * (m:ℝ)^(2*P.σ) * U.width (cutBox m hm y)^2 := by
  have k := cool_sum reg thr (Hits m hm y U) (binOf m y U) (bins m hm y U)
    (fun _ _ he => hit_bin he) (fun _ he te _ hf tf h' => hit_key reg he te hf tf h')
  refine k.trans ((mul_le_mul_of_nonneg_right (bins_le hd hr hk) thr).trans ?_)
  unfold threshold
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

theorem excess_bound (hd : b₀ ∣ m) (reg : RegT m (0,0) h) (thr : 0 ≤ threshold P m)
    (hr : 1024 ≤ U.width (cutBox m hm y)) (hk : U.k1 < 2^U.j) :
    max 0 (KP (cutBox m hm y) (cutRec m y h) U - P.C₀ * (m:ℝ)^(2*P.σ) * U.width (cutBox m hm y)^2) ≤
      hotHits P m hm y h U := by
  refine max_le hh_nn (sub_le_iff_le_add.2 ((kp_le h).trans ?_))
  refine le_trans ?_ (add_le_add le_rfl (cool_bound hd reg thr hr hk))
  unfold hotHits
  rw [← wsum_add]
  refine wsum_mono fun e he => ?_
  by_cases hot' : hot P m h e <;> simp [tick,hot']

theorem sw_eq (m : ℕ) (p : Site) (l : List TE) (v : TE → ℝ) :
    sw m p l v = wsum l (fun e => if Crs m p e.2 then v e else 0) := by
  induction l with
  | nil => simp [sw,wsum]
  | cons e l ih =>
    unfold sw wsum at *
    by_cases c : Crs m p e.2 <;> simp [c,ih]

theorem hh_level (hd : b₀ ∣ m) (hm : 0 < m) (P : Params) (y : Site × ℝ) (h : THist) (j : ℕ) :
    ∑ U ∈ tilesAt j, hotHits P m hm y h U ≤ 6 * sw m y.1 h.2 (vhot P m h) := by
  have mul : ∀ (l : List TE) (v : TE → ℝ), 6 * wsum l v = wsum l (fun e => 6*v e) := by
    intro l v
    induction l with
    | nil => simp [wsum]
    | cons e l ih => unfold wsum at *; simp [mul_add,ih]
  unfold hotHits
  rw [wsum_idx,sw_eq,mul]
  refine wsum_mono fun e he => ?_
  by_cases c : Crs m y.1 e.2
  · by_cases ht : hot P m h e
    · simpa [vhot,tick,ht,c] using all_faces hd hm j y e
    · simp [vhot,tick,ht,c]
  · have n : ∀ W, ¬ Hits m hm y W e := fun _ hw => c (hits_crs hw)
    simp [tick,n,c]

def K7 (P : Params) (d : ℝ) := 18 * d^(1-14*P.σ) * (lastLevel P.B d + 1 : ℝ)
theorem seven_sw (hd : b₀ ∣ m) (hm : 0 < m) (reg : RegT m (0,0) h) (thr : 0 ≤ threshold P m)
    (hb : (1024:ℝ) ≤ P.B) (bl : (P.B:ℝ) ≤ m) (y : Site × ℝ) :
    let Q := cutBox m hm y
    let lam := cutRec m y h
    ∑ U ∈ (allTiles P.B Q).filter (fun U => U.width Q ≤ 3*(m : ℝ)^(1-14*P.σ)),
      U.width Q * max 0 (KP Q lam U - P.C₀ * Q.s ^ (2*P.σ) * U.width Q^2) ≤
      K7 P m * sw m y.1 h.2 (vhot P m h) := by
  let Q := cutBox m hm y
  have b0 : 0 < P.B := by exact_mod_cast (show (0:ℝ) < P.B by linarith)
  have d0 : (0:ℝ) < m := by exact_mod_cast hm
  let s := 3*(m:ℝ)^(1-14*P.σ)
  have s0 : 0 ≤ s := by unfold s; positivity
  refine le_trans (b := s * ∑ U ∈ allTiles P.B Q, hotHits P m hm y h U) ?_ ?_
  · dsimp only
    rw [Finset.sum_filter,Finset.mul_sum]
    refine Finset.sum_le_sum fun U hU => ?_
    have hr : 1024 ≤ U.width Q := hb.trans (width_ge b0 bl hU)
    have hk := (mem_tilesAt_D.1 (mem_allTiles hU).2).2.1
    split
    next w => exact mul_le_mul w (excess_bound hd reg thr hr hk) (le_max_left _ _) s0
    · exact mul_nonneg s0 hh_nn
  · rw [tiles_eq]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => hh_level hd hm P y h j) s0) ?_
    unfold levels s K7 Q
    rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul]
    push_cast
    dsimp only [cutBox]
    exact le_of_eq (by ring)


theorem seven_est {Φ : ℕ → History → ℝ} {w : V3_D} {A' C η a : ℝ}
    (hd : b₀ ∣ m) (ms : MeasT Φ m) (ha : 0 < a)
    (mo : Moments P Φ m hm w o A' C)
    (thr : Real.exp 1 ≤ threshold P m) (hb : (1024:ℝ) ≤ P.B) (bl : (P.B:ℝ) ≤ m)
    (coef : (b₀:ℝ)/m * K7 P m / ((m:ℝ)^(-(9*P.σ))*(a^2*(m:ℝ)^3)) *
      (C * (m:ℝ)^(2*P.δ) * A') ≤ η) :
    mix P Φ m w o (miss (SevenOK P m hm a)) ≤ er η * Zper P Φ m w := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have k0 : 0 ≤ K7 P m := by unfold K7; positivity
  let V := (m:ℝ)^(-(9*P.σ))*(a^2*(m:ℝ)^3)
  have v0 : 0 < V := by unfold V; positivity
  refine le_trans ?_ (er_smul (by positivity) mo.crowd coef)
  refine mix_bound hd hm ms jm_seven fun h reg => ?_
  have t0 := (Real.exp_pos _).le.trans thr
  have c := sw_markov (E := SevenOK P m hm a) (h := h) (v := vhot P m h)
    hd hm o k0 v0 (fun _ => tick_nn _) (fun y hy =>
      ((not_le.1 hy).le.trans (seven_sw hd hm reg t0 hb bl y)))
  exact c.trans (mul_le_mul_left' (hot_sum hd hm reg thr) _)

end FH.DT
#print axioms FH.DT.seven_est

