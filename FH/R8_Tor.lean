/-
FH.R8_Tor. Identification of the two torus integrals on a positive multiple of b₀.
The inverse on a word only reads one period. On moves, DT.decode recovers the
original neighbour of each bond even when the bond wraps across the seam.
-/
import FH.DT_Tor
import FH.KQ_Low
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.R4 FH.DT FH.KQ FH.HX.Cu
variable {m n : ℕ}

lemma tor_sites (hd : b₀ ∣ m) (hm : 0 < m) :
    (cubeBox (m / b₀)).sites = (FHG.tbox m 1).sites := cube_sites hd hm

lemma tor_vol (hd : b₀ ∣ m) (hm : 0 < m) :
    (cubeBox (m / b₀)).vol = (FHG.tbox m m).vol := by
  have h1 : 1 ≤ m / b₀ := (Nat.one_le_div_iff (by norm_num [b₀])).2 (Nat.le_of_dvd hm hd)
  have h2 : b₀ * max (m / b₀) 1 = m := by rw [max_eq_left h1, Nat.mul_div_cancel' hd]
  unfold Box.vol cubeBox FHG.tbox
  dsimp only
  rw [h2, if_pos hm]
  congr 1
  exact_mod_cast h2

lemma red_mem (hm : 0 < m) (x : Site) : FHG.redT m x ∈ (FHG.tbox m 1).sites := by
  simp only [FHG.tbox, Box.sites, FHG.redT, Finset.mem_product, Finset.mem_Ico, zero_add]
  exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-- One torus word indexed either by sites in the box or by coordinates modulo m. -/
def sitesT (hd : b₀ ∣ m) (hm : 0 < m) : {x // x ∈ (cubeBox (m / b₀)).sites} ≃ Fin m × Fin m where
  toFun x := (⟨x.1.1.toNat, by have := mem_bxS.mp ((congrArg (fun z : Finset Site => x.1 ∈ z) (cube_sites hd hm)).mp x.2); dsimp at this; omega⟩,
              ⟨x.1.2.toNat, by have := mem_bxS.mp ((congrArg (fun z : Finset Site => x.1 ∈ z) (cube_sites hd hm)).mp x.2); dsimp at this; omega⟩)
  invFun i := ⟨((i.1 : ℕ), (i.2 : ℕ)), by rw [cube_sites hd hm, mem_bxS]; dsimp; omega⟩
  left_inv x := by
    have := mem_bxS.mp ((congrArg (fun z : Finset Site => x.1 ∈ z) (cube_sites hd hm)).mp x.2); dsimp at this
    apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
  right_inv i := by apply Prod.ext <;> apply Fin.ext <;> dsimp

def wordT (hd : b₀ ∣ m) (hm : 0 < m) :
    ({x // x ∈ (cubeBox (m / b₀)).sites} → Letter) ≃ (Fin m × Fin m → Letter) :=
  Equiv.arrowCongr (sitesT hd hm) (Equiv.refl _)

lemma per_word (hd : b₀ ∣ m) (hm : 0 < m) (w) :
    FHG.perW (wordT hd hm w) = wp m (w0 m w) := by
  funext x
  have hx := red_mem hm x
  rw [← tor_sites hd hm] at hx
  unfold wp w0 FHG.perW
  rw [dif_pos hm, dif_pos hx]
  apply congrArg w
  apply Subtype.ext
  have u := Int.emod_nonneg x.1 (b := m) (by omega)
  have v := Int.emod_nonneg x.2 (b := m) (by omega)
  apply Prod.ext <;> dsimp [sitesT, FHG.redT] <;> omega

lemma closes_iff {w : Word} (hm : 0 < m) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    run (bT m ts ev) w = some w ↔
      ∃ v, run (bT m ts ev) (wp m w) = some v ∧ ∀ x ∈ (FHG.tbox m 1).sites, v x = wp m w x := by
  constructor
  · intro h
    exact ⟨wp m w, (run_iff _ _ _).2 (run_red hm h), fun _ _ => rfl⟩
  · rintro ⟨v, hv, hx⟩
    apply (run_iff _ _ _).2
    intro x
    by_cases h : FHG.redT m x = x
    · have a := (run_iff _ _ _).1 hv x
      have e := hx x (by rw [← h]; exact red_mem hm x)
      rw [e, show wp m w x = w x by unfold wp; rw [h]] at a
      exact a
    · rw [TV_off h]
      rfl

lemma act_eq (w : Word) {ts : Fin n → ℝ} (ht : StrictMono ts) (ev : Fin n → FreeEvent) :
    (FH.P.TH m m w ts ev).acts = bT m ts ev :=
  chron_bT ht

lemma occ_eq {w : Word} (hd : b₀ ∣ m) (hm : 2 ≤ m) {ts : Fin n → ℝ} (ht : StrictMono ts)
    {ev : Fin n → FreeEvent} (he : ∀ i, Mv m (ev i)) (h : run (bT m ts ev) w = some w) :
    occupation (cubeBox (m / b₀)) w ((tH w ts ev).timed m) =
      (FH.P.TH m m (wp m w) ts ev).occ := by
  rw [occ_wp hm hd ht he h, FHG.THist.occ, act_eq _ ht]
  rfl

lemma current_eq (P : Params) (hd : b₀ ∣ m) (hm : 0 < m)
    (ev : Fin n → FreeEvent) (u : ℝ) :
    current P (cubeBox (m / b₀)) ev u = current P (FHG.tbox m m) ev u := by
  unfold current
  rw [tor_vol hd hm]

lemma flag_free {ev : Fin n → FreeEvent} (he : ∀ i, Mv m (ev i)) (P : Params) :
    ∏ i, amplitude P 0 (ev i) = (P.τ / 2) ^ n := by
  have h : ∀ i, amplitude P 0 (ev i) = P.τ / 2 := by
    intro i
    obtain ⟨x, o, a, b, a', b', h, -⟩ := he i
    rw [h]; rfl
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma vec_of (b : V3_D) : (FHG.Fld.of b).vec = b := by funext i; fin_cases i <;> rfl

lemma skew_one (b : V3_D) (l : FHG.FreeList) : FHG.skewF (FHG.Fld.of b) l = 1 := by
  simp [FHG.skewF, FHG.Fld.of, FHG.er]

lemma amp_zero {ev : Fin n → FreeEvent} (he : ∀ i, FHG.okT m (ev i))
    (hn : ¬ ∀ i, Mv m (ev i)) (P : Params) : ∏ i, amplitude P 0 (ev i) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hn
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hh := he i
  cases hv : ev i with
  | pin x a b => simp [amplitude]
  | move x o a b a' b' =>
    rw [hv] at hh
    exact absurd (show Mv m (ev i) from ⟨x, o, a, b, a', b', hv, hh⟩) hi

lemma tor_wT (P : Params) (S : State) (Φ : State → ℕ → MPot) (b : V3_D)
    (hd : b₀ ∣ m) (hm : 2 ≤ m) (w : Word) {ts : Fin n → ℝ} (ht : StrictMono ts)
    (ev : Fin n → FreeEvent) :
    FH.KQ.wT P (DT.tor Φ S) m b w ev ts =
      FHG.weightT P 0 (FHG.Fld.of b) (Φ S m) (FH.P.TH m m (wp m w) ts ev) := by
  classical
  have m0 : 0 < m := by omega
  unfold FH.KQ.wT FHG.weightT
  rw [tor_sites hd m0, skew_one, mul_one, act_eq _ ht, vec_of]
  by_cases he : ∀ i, Mv m (ev i)
  · have ht' := timed_bT (w := w) ht he
    by_cases hc : run (bT m ts ev) w = some w
    · have h1 := (closes_iff m0 ts ev).mp hc
      rw [if_pos ⟨he, ht' ▸ hc⟩, if_pos ⟨fun i => (he i).okT, h1⟩,
          tor_eq Φ S hm w ht he, occ_eq hd hm ht he hc, current_eq P hd m0,
          show (∏ i, amplitude P 0 ((FH.P.TH m m (wp m w) ts ev).fl.2.2 i)) = _ from flag_free he P]
      rfl
    · rw [if_neg (fun h => hc (ht' ▸ h.2)), if_neg (fun h => hc ((closes_iff m0 ts ev).mpr h.2))]
  · rw [if_neg (fun h => he h.1)]
    split_ifs with h
    · rw [show (∏ i, amplitude P 0 ((FH.P.TH m m (wp m w) ts ev).fl.2.2 i)) = 0 from amp_zero h.1 he P,
          zero_mul]
      exact ENNReal.ofReal_zero.symm
    · rfl

lemma same_simplex (hd : b₀ ∣ m) (hm : 0 < m) (n : ℕ) :
    simplex (cubeBox (m / b₀)) n = simplex (FHG.tbox m m) n := by
  have hx : (FHG.tbox m m).t1 = m := by simp [FHG.tbox, Box.t1, hm]
  unfold simplex
  rw [(cube_len hd hm).2, hx]
  rfl

lemma zper_as (P : Params) (Ψ : ℕ → History → ℝ) (m : ℕ) (b : V3_D) :
    Zper P Ψ m b = ∑ w : {x // x ∈ (cubeBox (m / b₀)).sites} → Letter,
      ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (cubeBox (m / b₀)) n, FH.KQ.wT P Ψ m b (w0 m w) ev ts := by
  rw [← ZperF_one, zperF_eq]; simp only [mul_one]

/-- Exact identification of the torus integrals of Parts D and G. The potential
    and external tilt are arbitrary. -/
theorem zper_tor (P : Params) (S : State) (Φ : State → ℕ → MPot) (b : V3_D)
    (hd : b₀ ∣ m) (hm : 0 < m) :
    Zper P (DT.tor Φ S) m b = FHG.Zper P 0 (FHG.Fld.of b) (Φ S m) m m := by
  classical
  have m2 : 2 ≤ m := le_trans (by norm_num [b₀] : 2 ≤ b₀) (Nat.le_of_dvd hm hd)
  rw [zper_as]
  unfold FHG.Zper FHG.ZT
  have x0 : FHG.edgeXT FHG.Graph.empty (FHG.Fld.of b).vec = 0 := Finset.sum_eq_zero fun e _ => Fin.elim0 e
  have c0 : (Finset.univ.filter fun v => (FHG.Graph.empty.node v).src ≠ 0).card = 0 := by
    rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_forall_notMem fun v => Fin.elim0 v
  rw [x0, c0, pow_zero, Real.exp_zero, mul_one, show FHG.er 1 = 1 from ENNReal.ofReal_one, one_mul]
  simp only [mul_one]
  rw [← (wordT hd hm).sum_comp]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [per_word]
  refine tsum_congr fun n => tsum_congr fun ev => ?_
  rw [← same_simplex hd hm n]
  exact setLIntegral_congr_fun (DR.simplex_meas _ _) fun ts ht => tor_wT P S Φ b hd m2 _ ht.1 ev

/-- The lower torus estimate used by D.16 follows from the γ case of the
    single periodic lower bound already used by D.13. -/
theorem gp16_of {P₀ : Params} {c : DConst} {G : State → ℕ → Prop} {Φ : State → ℕ → MPot} {cp : ℝ}
    (h : GP P₀ c (DT.tor Φ) G cp) : FH.KQ.GPlow P₀ c G Φ cp := by
  intro S d hS hd hG ht a ha z e he
  have g := h.2 S d (fun n => ⟨hS n, (hd n).1, hG n⟩) ht P₀.γ (Or.inl rfl) a ha z e he
  filter_upwards [g] with n hn
  dsimp only at hn
  rw [← zper_tor _ _ _ _ (hd n).1 (hd n).2]
  rw [KQ.low_iff] at hn
  convert hn using 3
  ring

end FH.R8
#print axioms FH.R8.zper_tor
#print axioms FH.R8.gp16_of
