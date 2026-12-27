/-
FH.SY_Conn: **connected nonempty supports for the prefix** (clause `conn` of `SymB`, `Supp` of FH.Q_Cut; text l. 554-575 "`X` is a finite connected set of unit cells", C.11(c)). A support of the stages is a ball `B(anchor, 4R_j)`, connected in the refined complex (`bconnB`);
touching refined cells touch unrefined cells at sup-distance `≤ 1` on the torus; in the window of the chart nothing crosses the seam. No axioms, no `sorry`.
-/
import FH.R6_Pref
import FH.R6_Bc
import FH.R6_OutB
import FH.Q_Cut
open FH.C FH.HI FH.PA FH.PB FH.R6
open FHGR.U (Adm3)
open FHG hiding Fld C17
set_option linter.all false
noncomputable section
namespace FH.SY
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- the centre of an unrefined cell -/
abbrev z0 (z : Pl d × Fin J) : RC d J := (z, none)
lemma z0_L (z : Pl d × Fin J) (o : Option (Fin 3)) : (z, o) = Lcc d J ![(z.1.1 : ℕ), (z.1.2 : ℕ), (z.2 : ℕ)] o := by
  obtain ⟨⟨x, y⟩, t⟩ := z
  have z : ∀ (n : ℕ) [NeZero n] (u : Fin n), ((((u : ℕ) : ℤ) % n).toNat) = (u : ℕ) := fun n _ u => by rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast u.2)]; simp
  exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (congrArg₂ Prod.mk (Fin.ext (z d x).symm) (Fin.ext (z d y).symm)) (Fin.ext (z J t).symm)) rfl
lemma nxt_L (z : Pl d × Fin J) (k : Fin 3) : z0 (nxt z k) = Lcc d J (Function.update ![((z.1.1 : ℕ) : ℤ), (z.1.2 : ℕ), (z.2 : ℕ)] k ((![((z.1.1 : ℕ) : ℤ), (z.1.2 : ℕ), (z.2 : ℕ)] : Fin 3 → ℤ) k + 1)) none := by
  obtain ⟨⟨x, y⟩, t⟩ := z
  have z : ∀ (n : ℕ) [NeZero n] (u : Fin n), ((((u : ℕ) : ℤ) % n).toNat) = (u : ℕ) := fun n _ u => by rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast u.2)]; simp
  fin_cases k
  · exact congrArg₂ Prod.mk (congrArg₂ Prod.mk rfl (Fin.ext (z J t).symm)) rfl
  · exact congrArg₂ Prod.mk (congrArg₂ Prod.mk rfl (Fin.ext (z J t).symm)) rfl
  · exact congrArg₂ Prod.mk (congrArg₂ Prod.mk (congrArg₂ Prod.mk (Fin.ext (z d x).symm) (Fin.ext (z d y).symm)) rfl) rfl
/-- a cell of the hull is at distance `≤ 1/2` from a refined cell of the set -/
lemma hul_near {S : Finset (RC d J)} {z : Pl d × Fin J} (h : z ∈ hul S) : ∃ c ∈ S, dP d J (pos (z0 z)) (pos c) ≤ 1 / 2 := by
  classical
  rcases (Finset.mem_filter.1 h).2 with h | ⟨k, h | ⟨z', e, h⟩⟩
  · exact ⟨_, h, by rw [dP_self]; norm_num⟩
  · refine ⟨_, h, ?_⟩
    rw [show z0 z = _ from z0_L z none, z0_L z (some k)]
    refine touch_L fun i => ?_
    unfold hf
    rw [abs_le]; split_ifs <;> constructor <;> simp_all <;> linarith
  · refine ⟨_, h, ?_⟩
    rw [← e, nxt_L, z0_L z' (some k)]
    refine touch_L fun i => ?_
    unfold hf
    by_cases hi : i = k
    · subst hi; rw [Function.update_self, abs_le]; push_cast; simp only [reduceCtorEq, if_false, if_true]; constructor <;> linarith
    · rw [Function.update_of_ne hi, if_neg (by simp : ¬ (none : Option (Fin 3)) = some i), if_neg (fun e : some k = some i => hi (Option.some.inj e).symm)]; simp
lemma hul_self {S : Finset (RC d J)} {c : RC d J} (h : c ∈ S) : c.1 ∈ hul S := by
  classical
  obtain ⟨z, o⟩ := c
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  cases o with
  | none => exact .inl h
  | some k => exact .inr ⟨k, .inl h⟩
lemma self_near (c : RC d J) : dP d J (pos (z0 c.1)) (pos c) ≤ 1 / 2 := by
  obtain ⟨z, o⟩ := c
  show dP d J (pos ((z, none) : RC d J)) (pos (z, o)) ≤ 1 / 2
  rw [z0_L z none, z0_L z o]
  refine touch_L fun i => ?_
  unfold hf
  rw [abs_le]; split_ifs <;> constructor <;> simp_all <;> linarith
/-- **no adjacency crosses the seam** -/
lemma one_ax {n : ℕ} (hn : 3 ≤ n) {a b : ℤ} (a1 : 1 ≤ a) (a2 : a < n) (b1 : 1 ≤ b) (b2 : b < n) (h : |cdf n ((a : ℝ) - b)| ≤ 3 / 2) : (a - b).natAbs ≤ 1 := by
  unfold cdf at h
  set k := round (((a : ℝ) - b) / n)
  have h1 : |((a - b - n * k : ℤ) : ℝ)| ≤ 3 / 2 := by push_cast; exact h
  have h2 : |a - b - n * k| ≤ 1 := by
    have : ((|a - b - n * k| : ℤ) : ℝ) < 2 := by rw [Int.cast_abs]; linarith
    have : |a - b - n * k| < 2 := by exact_mod_cast this
    omega
  obtain ⟨u1, u2⟩ := abs_le.1 h2
  have : k = 0 := by
    rcases lt_trichotomy k 0 with q | q | q
    · nlinarith
    · exact q
    · nlinarith
  rw [this] at u1 u2; omega
lemma tp_v {x : ℤ × ℤ} (h1 : 0 ≤ x.1) (h2 : x.1 < d) (h3 : 0 ≤ x.2) (h4 : x.2 < d) : (((tp d x).1 : ℕ) : ℤ) = x.1 ∧ (((tp d x).2 : ℕ) : ℤ) = x.2 := by
  constructor
  · show (((x.1 % d).toNat : ℕ) : ℤ) = _; rw [Int.emod_eq_of_lt h1 h2, Int.toNat_of_nonneg h1]
  · show (((x.2 % d).toNat : ℕ) : ℤ) = _; rw [Int.emod_eq_of_lt h3 h4, Int.toNat_of_nonneg h3]
lemma tj_v {t : ℤ} (h1 : 0 ≤ t) (h2 : t < J) : (((tj J t) : ℕ) : ℤ) = t := by
  show (((t % J).toNat : ℕ) : ℤ) = _; rw [Int.emod_eq_of_lt h1 h2, Int.toNat_of_nonneg h1]
/-- strictly inside the window -/
def ins (d J : ℕ) (z : Cell) : Prop := (1 ≤ z.1.1 ∧ z.1.1 < d) ∧ (1 ≤ z.1.2 ∧ z.1.2 < d) ∧ 1 ≤ z.2 ∧ z.2 < J
lemma cd_win (hd : 3 ≤ d) (hJ : 3 ≤ J) {z w : Cell} (hz : ins d J z) (hw : ins d J w) (h : dP d J (pos (z0 (tp d z.1, tj J z.2))) (pos (z0 (tp d w.1, tj J w.2))) ≤ 3 / 2) : cdist z w ≤ 1 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hz; obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ := hw
  obtain ⟨p1, p2⟩ := tp_v (d := d) (x := z.1) (by omega) a2 (by omega) a4
  obtain ⟨q1, q2⟩ := tp_v (d := d) (x := w.1) (by omega) b2 (by omega) b4
  have p3 := tj_v (J := J) (t := z.2) (by omega) a6; have q3 := tj_v (J := J) (t := w.2) (by omega) b6
  have P1 : (((tp d z.1).1 : ℕ) : ℝ) = z.1.1 := by exact_mod_cast p1
  have P2 : (((tp d z.1).2 : ℕ) : ℝ) = z.1.2 := by exact_mod_cast p2
  have P3 : (((tj J z.2) : ℕ) : ℝ) = z.2 := by exact_mod_cast p3
  have Q1 : (((tp d w.1).1 : ℕ) : ℝ) = w.1.1 := by exact_mod_cast q1
  have Q2 : (((tp d w.1).2 : ℕ) : ℝ) = w.1.2 := by exact_mod_cast q2
  have Q3 : (((tj J w.2) : ℕ) : ℝ) = w.2 := by exact_mod_cast q3
  unfold dP pos at h
  simp only [reduceCtorEq, if_false, add_zero, P1, P2, P3, Q1, Q2, Q3, add_sub_add_right_eq_sub] at h
  obtain ⟨h1, h⟩ := max_le_iff.1 h; obtain ⟨h2, h3⟩ := max_le_iff.1 h
  exact max_le (max_le (one_ax hd a1 a2 b1 b2 h1) (one_ax hd a3 a4 b3 b4 h2)) (one_ax hJ a5 a6 b5 b6 h3)
lemma cdist_sh (a : Site) (j : ℤ) (z w : Cell) : cdist ((z.1.1 + a.1, z.1.2 + a.2), z.2 + j) ((w.1.1 + a.1, w.1.2 + a.2), w.2 + j) = cdist z w := by
  unfold cdist; simp only [add_sub_add_right_eq_sub]
lemma lo_le {X : Finset Cell} {z : Cell} (hz : z ∈ X) (f : Cell → ℤ) : FH.PA.lo X f ≤ f z := by
  unfold FH.PA.lo; rw [dif_pos ⟨z, hz⟩]; exact Finset.inf'_le _ hz
/-- **a hull of a connected refined set, read in the window, is connected** -/
theorem conn_hul (hd : 8 ≤ d) (hJ : 4 ≤ J) {X : Finset Cell} (hf : fits d J X) {T : Finset (RC d J)} (hT : hul T = img d J X)
    (hc : ∀ x ∈ T, ∀ y ∈ T, Relation.ReflTransGen (fun u v => v ∈ T ∧ dP d J (pos u) (pos v) ≤ 1 / 2) x y) : FH.B.Conn X := by
  classical
  let sh : Cell → Cell := fun z => ((z.1.1 + (sA d X).1, z.1.2 + (sA d X).2), z.2 + sT J X)
  let pr : Cell → Pl d × Fin J := fun z => (tp d (sh z).1, tj J (sh z).2)
  have hin : ∀ z ∈ X, ins d J (sh z) := fun z hz => by
    obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6⟩ := hf.2 (sh z) (Finset.mem_image_of_mem _ hz)
    have l1 := lo_le hz (fun z => z.1.1); have l2 := lo_le hz (fun z => z.1.2); have l3 := lo_le hz (fun z => z.2)
    refine ⟨⟨?_, b2⟩, ⟨?_, b4⟩, ?_, b6⟩
    · show 1 ≤ z.1.1 + (2 * ((d : ℤ) / 8) - 2 * (FH.PA.lo X (fun z => z.1.1) / 2)); omega
    · show 1 ≤ z.1.2 + (2 * ((d : ℤ) / 8) - 2 * (FH.PA.lo X (fun z => z.1.2) / 2)); omega
    · show 1 ≤ z.2 + ((J : ℤ) / 4 - FH.PA.lo X fun z => z.2); omega
  have mi : ∀ {p}, p ∈ hul T → ∃ z ∈ X, pr z = p := fun {p} hp => by
    rw [hT] at hp; obtain ⟨w, hw, e⟩ := Finset.mem_image.1 hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw; exact ⟨z, hz, e⟩
  have im : ∀ z ∈ X, pr z ∈ hul T := fun z hz => by rw [hT]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hz)
  have adj : ∀ z ∈ X, ∀ w ∈ X, dP d J (pos (z0 (pr z))) (pos (z0 (pr w))) ≤ 3 / 2 → cdist z w ≤ 1 := fun z hz w hw h => by
    rw [← cdist_sh (sA d X) (sT J X)]; exact cd_win (by omega) (by omega) (hin z hz) (hin w hw) h
  intro z hz z' hz'
  obtain ⟨c, hcT, h1⟩ := hul_near (im z hz)
  obtain ⟨c', hcT', h1'⟩ := hul_near (im z' hz')
  have key : ∀ c', Relation.ReflTransGen (fun u v => v ∈ T ∧ dP d J (pos u) (pos v) ≤ 1 / 2) c c' → c' ∈ T ∧ ∀ w ∈ X, dP d J (pos (z0 (pr w))) (pos c') ≤ 1 / 2 → Relation.ReflTransGen (fun a b => b ∈ X ∧ cdist a b ≤ 1) z w := by
    intro c' h
    induction h with
    | refl =>
      refine ⟨hcT, fun w hw h2 => .single ⟨hw, adj z hz w hw ?_⟩⟩
      have := dP_tri (d := d) (J := J) (pos (z0 (pr z))) (pos c) (pos (z0 (pr w))); rw [dP_symm (pos c)] at this; linarith
    | @tail u v _ huv ih =>
      refine ⟨huv.1, fun w hw h2 => ?_⟩
      obtain ⟨m, hm, e⟩ := mi (hul_self ih.1)
      have hn : dP d J (pos (z0 (pr m))) (pos u) ≤ 1 / 2 := by rw [e]; exact self_near u
      refine (ih.2 m hm hn).tail ⟨hw, adj m hm w hw ?_⟩
      have t1 := dP_tri (d := d) (J := J) (pos (z0 (pr m))) (pos u) (pos (z0 (pr w)))
      have t2 := dP_tri (d := d) (J := J) (pos u) (pos v) (pos (z0 (pr w))); rw [dP_symm (pos v) (pos (z0 (pr w)))] at t2
      linarith [huv.2]
  exact (key c' (hc c hcT c' hcT')).2 z' hz' h1'
/-! ## the prefix -/
/-- every support of the stages is a ball of radius `4R_j` -/
lemma sup_ball {M : PM} {g : ℝ} (c : FH.C.Cst) (R₀ : ℝ) (F₀ : Fam M g) : ∀ (k : ℕ) (a : (stage c R₀ F₀ k).1.ι), ∃ b, ∃ j < k, (stage c R₀ F₀ k).1.sup a = M.B b (4 * c.Rj R₀ j)
  | 0, a => a.elim
  | k + 1, .inl a => by obtain ⟨b, j, hj, e⟩ := sup_ball c R₀ F₀ k a; exact ⟨b, j, by omega, e⟩
  | k + 1, .inr a => ⟨_, k, by omega, rfl⟩
section
variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ}
/-- **connected supports**, on every torus with `d ≥ 8`, `J ≥ 4` -/
theorem prefTB_conn {d J : ℕ} [NeZero d] [NeZero J] (hd : 8 ≤ d) (hJ : 4 ≤ J) {k : ℕ} (hR : ∀ j < k, 1 ≤ 4 * (cq cst F q).Rj q.R₀ j) (y : FHG.Fld) (g : ℝ) {X : Finset Cell} (hX : ¬ FH.B.Conn X) (h mk) :
    FH.R6.prefTB D b cst F q μ m d J k y g X h mk = 0 := by
  classical
  unfold FH.R6.prefTB
  split_ifs with h1 hf
  · rfl
  · unfold FH.R6.valB
    split_ifs
    · refine (tsum_congr fun a => ?_).trans tsum_zero
      refine if_neg fun e => hX ?_
      obtain ⟨p, j, hj, es⟩ := sup_ball (cq cst F q) q.R₀ (famC (F0B b q.ε (Pm' D F q μ m) y.hor d J (cq cst F q).κ g)) k a
      have es' : (FH.R6.stB D b cst F q μ m d J y.hor g k).1.sup a = Bl (d := d) (J := J) p (4 * (cq cst F q).Rj q.R₀ j) := es
      rw [es'] at e
      exact conn_hul hd hJ hf e (bconnB p (hR j hj)).2
    · rfl
  · rfl
lemma sid_8 (r : ℝ) : 8 ≤ sid r := by unfold sid; omega
/-- **clause `conn` of `SymB`** -/
theorem prefB_conn {k : ℕ} (hR : ∀ j < k, 1 ≤ 4 * (cq cst F q).Rj q.R₀ j) (y : FHG.Fld) (g : ℝ) (X) (hX : ¬ FH.B.Conn X) (h mk) : FH.R6.prefB D b cst F q μ m k y g X h mk = 0 :=
  prefTB_conn (sid_8 _) ((by norm_num : 4 ≤ 8).trans (sid_8 _)) hR y g hX h mk
lemma Rj_ge {c : FH.C.Cst} {R₀ : ℝ} (hr : 1 ≤ c.ϱ) (h : 1 ≤ 4 * R₀) (j : ℕ) : 1 ≤ 4 * c.Rj R₀ j := by
  have := one_le_pow₀ hr (n := j)
  unfold FH.C.Cst.Rj
  nlinarith
/-- **`Supp` for the prefix**, at every stage, field, rate and list of markers -/
theorem supp_prefB (hr : 1 ≤ (cq cst F q).ϱ) (h0 : 1 ≤ 4 * q.R₀) (k : ℕ) (y : FHG.Fld) (g : ℝ) (mk) : FH.Supp fun X h => FH.R6.prefB D b cst F q μ m k y g X h mk :=
  ⟨fun h => FH.R6.prefB_empty h mk, fun X hX h => prefB_conn (fun j _ => Rj_ge hr h0 j) y g X hX h mk⟩
end
/-! ## closure of `Supp` -/
theorem supp_zero : FH.Supp fun _ _ => 0 := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
theorem supp_add {Φ Ψ : FH.Potential} (h : FH.Supp Φ) (h' : FH.Supp Ψ) : FH.Supp fun X w => Φ X w + Ψ X w :=
  ⟨fun w => by dsimp only; rw [h.1, h'.1, add_zero], fun X hX w => by dsimp only; rw [h.2 X hX, h'.2 X hX, add_zero]⟩
theorem supp_smul {Φ : FH.Potential} (h : FH.Supp Φ) (c : ℝ) : FH.Supp fun X w => c * Φ X w :=
  ⟨fun w => by dsimp only; rw [h.1, mul_zero], fun X hX w => by dsimp only; rw [h.2 X hX, mul_zero]⟩
theorem supp_sum {ι : Type} (s : Finset ι) {Φ : ι → FH.Potential} (h : ∀ i ∈ s, FH.Supp (Φ i)) : FH.Supp fun X w => ∑ i ∈ s, Φ i X w :=
  ⟨fun w => Finset.sum_eq_zero fun i hi => (h i hi).1 w, fun X hX w => Finset.sum_eq_zero fun i hi => (h i hi).2 X hX w⟩
theorem supp_tsum {ι : Type} {Φ : ι → FH.Potential} (h : ∀ i, FH.Supp (Φ i)) : FH.Supp fun X w => ∑' i, Φ i X w :=
  ⟨fun w => by dsimp only; simp only [(h _).1, tsum_zero], fun X hX w => by dsimp only; simp only [(h _).2 X hX, tsum_zero]⟩
theorem supp_lim {Φ : ℕ → FH.Potential} {Ψ : FH.Potential} (h : ∀ i, FH.Supp (Φ i)) (hl : ∀ X w, Filter.Tendsto (fun i => Φ i X w) Filter.atTop (nhds (Ψ X w))) : FH.Supp Ψ :=
  ⟨fun w => tendsto_nhds_unique (hl ∅ w) (by simp only [(h _).1]; exact tendsto_const_nhds), fun X hX w => tendsto_nhds_unique (hl X w) (by simp only [(h _).2 X hX]; exact tendsto_const_nhds)⟩
/-! ## in the range of the theorem -/
/-- **with the constants of C.4 (`CstB6`) both conditions hold above a threshold** -/
theorem supp_range [FHGR.U.Item3] {Cf : ℝ → ℝ} {D : Local} {cst : CstF} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) (b : SBas D) : ∃ t : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → ∀ (μ m : ℝ) (k : ℕ) (y : FHG.Fld) (g : ℝ) (mk),
    FH.Supp fun X h => FH.R6.prefB D b cst F q μ m k y g X h mk := by
  obtain ⟨Cv, -, h1⟩ := h1
  refine ⟨fun F => (t1 F).sup ⟨0, fun _ _ _ _ => 1, 1, one_pos⟩, fun F hF hτ q hq μ m k y g mk => ?_⟩
  obtain ⟨C4, -, h1⟩ := h1 F hF hτ
  have hc := (h1 q hq.left).1.1.1
  have hR : (1 : ℝ) ≤ q.R₀ := hq.right.R.2
  exact supp_prefB (by linarith [hc.r.1]) (by linarith) k y g mk
end FH.SY
#print axioms FH.SY.prefB_conn
#print axioms FH.SY.supp_range
