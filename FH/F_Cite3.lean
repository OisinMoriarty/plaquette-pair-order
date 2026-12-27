/-
FH.F_Cite3: Lemma F.3 (l. 3591–3599) from Lemma F.1 and Lemma F.4. The count identity (Lemma B.5) and the Jensen step are proved.
-/
import FH.F_Cite2
import FH.Sanity
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {rk : RankRule} {X : Fixd}

/-! ## Lemma B.5 for the unmarked kernel: the pin signs add up to `m`, so `M ≥ |m|` -/
theorem count_app {R : Finset Site} {u : Unit1} {w v : Word} (hu : u.x ∈ R) (h : u.app w = some v) : count R v = count R w + u.dn := by
  classical
  unfold Unit1.app at h
  split at h
  · rename_i e
    obtain rfl := Option.some.inj h
    unfold count Unit1.dn
    rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase R (fun x => (w x).n) hu]
    have : ∑ x ∈ R.erase u.x, (Function.update w u.x u.a' x).n = ∑ x ∈ R.erase u.x, (w x).n :=
      Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [this, Function.update_self, e]; ring
  · cases h
def usDn (us : List Unit1) : ℤ := (us.map Unit1.dn).sum
theorem count_runUnits {R : Finset Site} : ∀ {us : List Unit1} {w v : Word}, (∀ u ∈ us, u.x ∈ R) → runUnits us w = some v →
    count R v = count R w + usDn us
  | [], w, v, _, h => by obtain rfl := Option.some.inj h; simp [usDn]
  | u :: us, w, v, hu, h => by
    obtain ⟨z, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [count_runUnits (fun u' h' => hu u' (List.mem_cons_of_mem _ h')) h2, count_app (hu u List.mem_cons_self) h1]
    simp [usDn]; ring
theorem count_run {R : Finset Site} : ∀ {l : List Timed} {w v : Word}, (∀ a ∈ l, ∀ u ∈ a.us, u.x ∈ R) → run l w = some v →
    count R v = count R w + (l.map fun a => usDn a.us).sum
  | [], w, v, _, h => by obtain rfl := Option.some.inj h; simp
  | a :: l, w, v, hu, h => by
    obtain ⟨z, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [count_run (fun a' h' => hu a' (List.mem_cons_of_mem _ h')) h2, count_runUnits (hu a List.mem_cons_self) h1]
    simp; ring
def evDn (e : FreeEvent) : ℤ := usDn e.units
theorem evDn_le {R : Finset Site} {e : FreeEvent} (h : e.ok R) : |evDn e| ≤ if e.isPin then 1 else 0 := by
  cases e with
  | move x h' a b a' b' =>
    have := (ordMove_conserves _ _ _ _ h.2.2).1
    simp only [evDn, usDn, FreeEvent.units, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Unit1.dn, FreeEvent.isPin]
    simp; omega
  | pin x a a' =>
    have := (pinMove_spec _ _ h.2).1
    simp only [evDn, usDn, FreeEvent.units, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Unit1.dn, FreeEvent.isPin]
    rcases this with h | h <;> simp [h]
def pinsOf {n : ℕ} (ev : Fin n → FreeEvent) : ℕ := (Finset.univ.filter fun i => (ev i).isPin = true).card
/-- `M ≥ |m|` on every history of nonzero weight -/
theorem pins_ge (P : Params) (g : ℝ) (b Φ) {Q : Box} {lam : Record} (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent)
    (h : weight P g b Φ Q lam.wlo lam.whi lam.timed ts ev ≠ 0) : (netCount Q lam).natAbs ≤ pinsOf ev := by
  classical
  unfold weight at h
  simp only at h
  split at h
  · rename_i hc
    obtain ⟨hok, v, hv, hvw⟩ := hc
    have hp : (allActs lam.timed ts ev).Perm (lam.timed ++ List.ofFn fun i => ⟨ts i, (ev i).units, (ev i).isPin⟩) := List.mergeSort_perm _ _
    have hsite : ∀ a ∈ allActs lam.timed ts ev, ∀ u ∈ a.us, u.x ∈ Q.sites := by
      intro a ha u hu
      rcases List.mem_append.1 (hp.mem_iff.1 ha) with h1 | h1
      · obtain ⟨a', h2, rfl⟩ := List.mem_map.1 h1
        rw [List.mem_singleton.1 hu]; exact hs _ h2
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h1
        have := hok i
        cases he : ev i with
        | move x h' a b a' b' =>
          rw [he] at this hu
          rcases List.mem_cons.1 hu with rfl | h3
          · exact this.1
          · rw [List.mem_singleton.1 h3]; exact this.2.1
        | pin x a a' => rw [he] at this hu; rw [List.mem_singleton.1 hu]; exact this.1
    have e1 := count_run hsite hv
    have e2 : count Q.sites v = count Q.sites lam.whi := Finset.sum_congr rfl fun x hx => by rw [hvw x hx]
    rw [(hp.map fun a => usDn a.us).sum_eq, List.map_append, List.sum_append] at e1
    have e3 : (lam.timed.map fun a => usDn a.us).sum = sumDn lam.acts := by
      unfold Record.timed sumDn; rw [List.map_map]; congr 1
      exact List.map_congr_left fun a _ => by simp [usDn]
    have e4 : ((List.ofFn fun i => (⟨ts i, (ev i).units, (ev i).isPin⟩ : Timed)).map fun a => usDn a.us).sum = ∑ i, evDn (ev i) := by
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    rw [e3, e4, e2] at e1
    have e5 : netCount Q lam = ∑ i, evDn (ev i) := by unfold netCount; linarith
    have : |netCount Q lam| ≤ pinsOf ev := by
      rw [e5]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => evDn_le (hok i)).trans (le_of_eq ?_))
      simp [pinsOf]
    rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  · exact absurd rfl h

/-! ## Kernel as a sum over labels; dependence on the pin activity -/
theorem weight_g (P : Params) {g : ℝ} (hg : 0 ≤ g) (b Φ Q w w' pres) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g b Φ Q w w' pres ts ev = er (g ^ pinsOf ev) * weight P 1 b Φ Q w w' pres ts ev := by
  classical
  unfold weight
  simp only
  split
  · rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    congr 2
    have : ∀ i, amplitude P g (ev i) = (if (ev i).isPin = true then g else 1) * amplitude P 1 (ev i) := by
      intro i; cases ev i <;> simp [amplitude, FreeEvent.isPin]; ring
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib, Finset.prod_ite]
    simp [pinsOf]
  · simp
abbrev Lab := Σ n : ℕ, Fin n → FreeEvent
def labW (P : Params) (b : Fin 3 → ℝ) (Φ : History → ℝ) (Q : Box) (w w' : Word) (pres : List Timed) (i : Lab) : ℝ≥0∞ := ∫⁻ ts in simplex Q i.1, weight P 1 b Φ Q w w' pres ts i.2
/-- functionals that depend on the labels only -/
theorem kernelF_lab (P : Params) {g : ℝ} (hg : 0 ≤ g) (b Φ Q w w' pres) (F : Lab → ℝ≥0∞) (hF : ∀ i, F i ≠ ⊤) :
    kernelF P g b Φ Q w w' pres (fun fl => F ⟨fl.1, fl.2.2⟩) = ∑' i : Lab, er (g ^ pinsOf i.2) * labW P b Φ Q w w' pres i * F i := by
  unfold kernelF
  rw [ENNReal.tsum_sigma' fun i : Lab => er (g ^ pinsOf i.2) * labW P b Φ Q w w' pres i * F i]
  refine tsum_congr fun n => tsum_congr fun ev => ?_
  unfold labW
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_mul_const' _ _ (hF _)]
  exact lintegral_congr fun ts => by simp only; rw [weight_g P hg]

/-- Jensen, from `1 + z ≤ e^z`, for weights `W` with `W·e^{κk} = e^{κk}W` summed over labels. -/
theorem jensen_sum {ι : Type} (W : ι → ℝ≥0∞) (k : ι → ℕ) (m : ℕ) {κ Y : ℝ} (hκ : 0 ≤ κ) (hk : ∀ i, W i ≠ 0 → m ≤ k i)
    (h0 : ∑' i, W i ≠ ⊤) (h1 : er (Real.exp (-(κ * m) - Y)) * ∑' i, er (Real.exp (κ * k i)) * W i ≤ ∑' i, W i) :
    er κ * ∑' i, W i * ((k i - m : ℕ) : ℝ≥0∞) ≤ er Y * ∑' i, W i := by
  have pt : ∀ i, er κ * (W i * ((k i - m : ℕ) : ℝ≥0∞)) + W i ≤ er Y * W i + er (Real.exp (-(κ * m) - Y)) * (er (Real.exp (κ * k i)) * W i) := by
    intro i
    by_cases hW : W i = 0
    · simp [hW]
    have hm := hk i hW
    have e1 : er κ * (W i * ((k i - m : ℕ) : ℝ≥0∞)) + W i = er (κ * ((k i : ℝ) - m) + 1) * W i := by
      have hpos : (0 : ℝ) ≤ k i - m := by have : (m : ℝ) ≤ k i := by exact_mod_cast hm
                                          linarith
      simp only [er]
      rw [ENNReal.ofReal_add (mul_nonneg hκ hpos) zero_le_one, ENNReal.ofReal_mul hκ, ENNReal.ofReal_one, ← Nat.cast_sub hm, ENNReal.ofReal_natCast]; ring
    rw [e1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← add_mul]
    gcongr
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    have := Real.add_one_le_exp (-(κ * m) - Y + κ * k i)
    linarith
  have s := ENNReal.tsum_le_tsum pt
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left] at s
  exact (ENNReal.add_le_add_iff_right h0).1 (s.trans (add_le_add le_rfl h1))

theorem Zo_lab (P : Params) {g : ℝ} (hg : 0 ≤ g) (Φ ext Q lam) :
    Zo P g 0 Φ ext Q lam = ∑' i : Lab, er (g ^ pinsOf i.2) * labW P 0 (PhiOnM Φ Q ext []) Q lam.wlo lam.whi lam.timed i := by
  have := kernelF_lab P hg 0 (PhiOnM Φ Q ext []) Q lam.wlo lam.whi lam.timed (fun _ => 1) fun _ => ENNReal.one_ne_top
  simpa using this
theorem Zo_labF (P : Params) {g : ℝ} (hg : 0 ≤ g) (Φ ext Q lam) (F : ℕ → ℕ) :
    ZoF P g 0 Φ ext Q lam (fun fl => ((F (nPins fl) : ℕ) : ℝ≥0∞)) =
      ∑' i : Lab, er (g ^ pinsOf i.2) * labW P 0 (PhiOnM Φ Q ext []) Q lam.wlo lam.whi lam.timed i * ((F (pinsOf i.2) : ℕ) : ℝ≥0∞) :=
  kernelF_lab P hg 0 (PhiOnM Φ Q ext []) Q lam.wlo lam.whi lam.timed (fun i => ((F (pinsOf i.2) : ℕ) : ℝ≥0∞)) fun _ => ENNReal.natCast_ne_top _

theorem lower_exp {x : ℝ} {Z : ℝ≥0∞} (h : lower x Z) (hZ : Z ≠ ⊤) : er (Real.exp x) ≤ Z := by
  unfold lower logZ at h
  by_cases h0 : Z = 0
  · simp [h0] at h
  simp only [h0, hZ, if_false] at h
  have h' : x ≤ Real.log Z.toReal := by exact_mod_cast h
  rw [← ENNReal.ofReal_toReal hZ]
  exact ENNReal.ofReal_le_ofReal ((Real.le_log_iff_exp_le (ENNReal.toReal_pos h0 hZ)).1 h')
theorem upper_exp {x : ℝ} {Z : ℝ≥0∞} (h : upper Z x) : Z ≤ er (Real.exp x) := by
  unfold upper logZ at h
  by_cases h0 : Z = 0
  · simp [h0]
  by_cases h1 : Z = ⊤
  · simp [h1] at h
  simp only [h0, h1, if_false] at h
  have h' : Real.log Z.toReal ≤ x := by exact_mod_cast h
  rw [← ENNReal.ofReal_toReal h1]
  exact ENNReal.ofReal_le_ofReal ((Real.log_le_iff_le_exp (ENNReal.toReal_pos h0 h1)).1 h')

/-- The Jensen step of F.3: `(η-η')E(M-|m|) ≤ U - L + η'|m|`. -/
theorem jensen_F3 (P : Params) (Φ ext) {Q : Box} {lam : Record} (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) {t t' U L : ℝ} (ht : 0 ≤ t') (htt : t' ≤ t)
    (hU : upper (Zo P (gOf (er t')) 0 Φ ext Q lam) U)
    (hL : (L : EReal) ≤ logZ (Zo P (gOf (er t)) 0 Φ ext Q lam) + ((Hm (er t) (netCount Q lam) : ℝ≥0∞) : EReal)) :
    er (t - t') * (ZoF P (gOf (er t)) 0 Φ ext Q lam (fun fl => ((nPins fl - (netCount Q lam).natAbs : ℕ) : ℝ≥0∞)) /
      Zo P (gOf (er t)) 0 Φ ext Q lam) ≤ er (U - L + t' * |(netCount Q lam : ℝ)|) ∧ Zo P (gOf (er t)) 0 Φ ext Q lam ≠ 0 ∧ Zo P (gOf (er t)) 0 Φ ext Q lam ≠ ⊤ := by
  set m := (netCount Q lam).natAbs with hm
  have hmr : |(netCount Q lam : ℝ)| = m := by rw [hm, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hgt : ∀ {x : ℝ}, 0 ≤ x → gOf (er x) = Real.exp (-x) := fun {x} hx => by simp [gOf, ENNReal.toReal_ofReal hx]
  have t0 := ht.trans htt
  set w := labW P 0 (PhiOnM Φ Q ext []) Q lam.wlo lam.whi lam.timed
  set W : Lab → ℝ≥0∞ := fun i => er (Real.exp (-t) ^ pinsOf i.2) * w i
  have hZ : Zo P (gOf (er t)) 0 Φ ext Q lam = ∑' i, W i := by rw [hgt t0]; exact Zo_lab P (Real.exp_pos _).le Φ ext Q lam
  have hZ' : Zo P (gOf (er t')) 0 Φ ext Q lam = ∑' i, er (Real.exp ((t - t') * pinsOf i.2)) * W i := by
    rw [hgt ht, Zo_lab P (Real.exp_pos _).le Φ ext Q lam]
    refine tsum_congr fun i => ?_
    simp only [W, w]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 3; ring
  have hle : Zo P (gOf (er t)) 0 Φ ext Q lam ≤ Zo P (gOf (er t')) 0 Φ ext Q lam := by
    rw [hZ, hZ']
    refine ENNReal.tsum_le_tsum fun i => le_mul_of_one_le_left (zero_le _) ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
  have hU' := upper_exp hU
  have hfin : Zo P (gOf (er t)) 0 Φ ext Q lam ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle.trans hU')
  have hHm : ((Hm (er t) (netCount Q lam) : ℝ≥0∞) : EReal) = ((t * m : ℝ) : EReal) := by
    unfold Hm
    rw [← hm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul t0, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  have hL' : lower (L - t * m) (Zo P (gOf (er t)) 0 Φ ext Q lam) := by
    unfold lower
    rw [hHm] at hL
    rw [EReal.coe_sub]
    exact EReal.sub_le_of_le_add hL
  have hL2 := lower_exp hL' hfin
  have hne : Zo P (gOf (er t)) 0 Φ ext Q lam ≠ 0 := fun e => by
    rw [e] at hL2; exact absurd hL2 (not_le.2 (ENNReal.ofReal_pos.2 (Real.exp_pos _)))
  refine ⟨?_, hne, hfin⟩
  have key := jensen_sum W (fun i => pinsOf i.2) m (κ := t - t') (Y := U - L + t' * m) (by linarith) (fun i hi => ?_) (by rw [← hZ]; exact hfin) ?_
  · rw [hmr, ← mul_div_assoc]
    refine ENNReal.div_le_of_le_mul ?_
    rw [hZ]
    have e := Zo_labF P (Real.exp_pos (-t)).le Φ ext Q lam fun k => k - m
    rw [hgt t0]
    refine le_trans (le_of_eq ?_) key
    congr 1
  · by_contra hlt
    apply hi
    have : w i = 0 := by
      simp only [w, labW]
      refine (lintegral_congr fun ts => ?_).trans lintegral_zero
      by_contra hne'
      exact hlt (pins_ge P 1 0 _ hs ts i.2 hne')
    simp [W, this]
  · rw [← hZ', ← hZ]
    refine le_trans (mul_le_mul' le_rfl hU') (le_trans (le_of_eq ?_) hL2)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring

/-! ## Lemma F.4 applied to the unmarked kernel -/
/-- the caps read as matrix units in the strip of width 16 -/
def strip (lam : Record) : Record := ⟨lam.wlo, lam.whi, lam.acts.map fun a => { a with kind := .half }⟩
theorem presG_strip (Q : Box) (lam : Record) : presG Q (strip lam) Graph.empty = lam.timed := by
  classical
  have : (strip lam).acts.filter (fun a => a.kind ≠ .cap) = (strip lam).acts := by
    apply List.filter_eq_self.2; intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha; simp
  unfold presG
  rw [this]
  simp [strip, Record.timed, Graph.empty, Function.comp_def]
theorem Zw_strip (rk : RankRule) (P : Params) (g : ℝ) (Φ : MPot) (ext : ExtM) (Q : Box) (lam : Record) (H : ℝ≥0∞) :
    Zw rk P g 0 Φ ext Q (strip lam) Graph.empty H [] (fun fl => tilt P ⟨Q, strip lam, Graph.empty, fl, false⟩ fun _ => 0) = Zo P g 0 Φ ext Q lam := by
  classical
  have e1 : nSrc Q Graph.empty = 0 := by unfold nSrc; rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_forall_notMem fun v => v.elim0
  have e2 : ∀ D f, edgeX Q D Graph.empty f = 0 := fun D f => Finset.sum_eq_zero fun e _ => e.elim0
  have e3 : ∀ fl, tilt P ⟨Q, strip lam, Graph.empty, fl, false⟩ (fun _ => 0) = 1 := by
    intro fl
    have : Xf P 1 ⟨Q, strip lam, Graph.empty, fl, false⟩ (fun _ => (0 : Fin 3 → ℝ)) = 0 := by
      unfold Xf
      rw [show edgeX Q 1 Graph.empty (fun _ => (0 : Fin 3 → ℝ)) = 0 from e2 _ _]
      simp
      exact Finset.sum_eq_zero fun i _ => by split <;> rfl
    unfold tilt
    rw [show (fun z => (fun _ : V3 => (0 : Fin 3 → ℝ)) (Q.abs z)) = fun _ => (0 : Fin 3 → ℝ) from rfl, this]; simp
  have e4 : (Graph.empty).marks = [] := by simp [Graph.marks, Graph.empty]
  have e5 : (∑ e : Fin Graph.empty.E, if Full Q Graph.empty e then (Graph.empty.edge e).charge else 0) = 0 := Finset.sum_eq_zero fun e _ => e.elim0
  unfold Zw ZG Zo ZoF
  rw [e1, e2, e4, e5, presG_strip]
  simp only [e3]
  simp [strip]
theorem strip_unrestr {P : Params} {H : ℝ≥0∞} {Q : Box} {lam : Record} (h : Adm P H Q lam) : Unrestr Q (strip lam) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.1.1 b hb
  refine ⟨rfl, h1, h2, h3, b.f, ?_⟩
  change faceDepth Q b.f b.u.x b.t ≤ 16
  cases hk : b.kind with
  | cap => linarith [h.2 b hb hk]
  | added =>
    have : b ∈ lam.added := by unfold Record.added; simp [hb, hk]
    rw [h.1.2.1] at this; cases this
  | half =>
    have h6 := (h4 hk).1
    have h7 := h5 (by rw [hk]; decide)
    cases hf : b.f <;> rw [hf] at h6 h7 <;> first | (exact absurd h6 (by decide)) | (simp only [faceDepth, h7.2 hk]; push_cast; linarith)

theorem graphOk_empty (Q : Box) : GraphOk Q Graph.empty :=
  ⟨fun e => e.elim0, fun e => e.elim0, fun e => e.elim0, fun v => v.elim0, fun v => v.elim0, fun v => v.elim0, fun v => v.elim0, fun v => v.elim0⟩

/-- F.4 at the price `η' = c'D^{ξ₁}`: `log Z_∘(η') ≤ p|Q| + C D^{2+σ}`. All hypotheses of F.4 are checked. -/
theorem F4_for_Zo (hX : FixOk X) (h4 : F_4 rk X) {c' : ℝ} (hc' : 0 < c') : ∃ C > 0, ∀ c, Sq rk X c → ∀ᶠ n in atTop,
    ∀ Q lam ext, Q.IsCube → Q.s = (c n).D → Adm (c n).P (c n).H Q lam → ext.fits Q lam →
      upper (Zo (c n).P (gOf (er (c' * (c n).D ^ X.P₀.ξ₁))) 0 (c n).Φ ext Q lam) ((c n).P.p * Q.vol + C * (c n).D ^ (2 + X.P₀.σ)) := by
  have hξ := ξ_pos hX
  have hξ1 : X.P₀.ξ₁ < 1 := by linarith [hX.g4, θ_pos hX]
  have hcs := cstar_pos X.P₀
  have hσ := hX.g11.1
  have hσ1 : X.P₀.σ < 1 := by linarith [hX.g11.2.1, hX.g1, hX.g2, ξ_pos hX, hX.g11.2.2.2.2.2.1]
  -- width of the cubes
  set r := min ((c' / cstar X.P₀) ^ (1 / X.P₀.ξ₁)) (1 / 2)
  have hr : 0 < r := lt_min (Real.rpow_pos_of_pos (by positivity) _) (by norm_num)
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  have hrc : cstar X.P₀ * r ^ X.P₀.ξ₁ ≤ c' := by
    have : r ^ X.P₀.ξ₁ ≤ c' / cstar X.P₀ := by
      calc r ^ X.P₀.ξ₁ ≤ ((c' / cstar X.P₀) ^ (1 / X.P₀.ξ₁)) ^ X.P₀.ξ₁ := Real.rpow_le_rpow hr.le (min_le_left _ _) hξ.le
        _ = _ := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hξ.ne', Real.rpow_one]
    rwa [le_div_iff₀ hcs, mul_comm] at this
  set q := max 1 (max (2 / r) (2 / c'))
  have hq1 : 1 ≤ q := le_max_left _ _
  have hqr : 2 / r ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hqc : 2 / c' ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₃, hC₃, C₄, hC₄, h⟩ := h4 q 1 ∅ hq1 one_pos
  refine ⟨C₄ * (9 / 4 * r ^ (-1 + X.P₀.σ) + 33 * r ^ X.P₀.σ), by positivity, fun c hc => ?_⟩
  filter_upwards [hc.top.eventually_ge_atTop 256] with n hn Q lam ext hQ hQs had hfit
  have hpr := hc.pri n
  have hP : SameP X.P₀ (c n).P := hpr.same
  set D := (c n).D
  have hD0 : 0 < D := by linarith
  have hw : r * D ≤ (1 - X.cgap) * D := by
    have := (hX.gap.2.trans (min_le_right _ _)); gcongr; linarith
  obtain ⟨-, hL, hLe⟩ := cube_L hQ (by rw [hQs]; exact hn)
  have hL' : (Q.L2 : ℝ) ≤ 3 / 2 * D := by rw [← hLe, ← hQs]; exact hL
  have hL1 : (Q.L1 : ℝ) ≤ 3 / 2 * D := by rw [← hQs]; exact hL
  have hlen : Q.len = D := hQ.2.2.2.trans hQs
  have hdiam : D ≤ Q.diam := by
    unfold Box.diam; rw [hlen]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (Q.L1 : ℝ), sq_nonneg (Q.L2 : ℝ)])
  have hdiam2 : Q.diam ^ 2 ≤ 11 / 2 * D ^ 2 := by
    unfold Box.diam; rw [Real.sq_sqrt (by positivity), hlen]
    have a := pow_le_pow_left₀ (Nat.cast_nonneg _) hL1 2
    have b := pow_le_pow_left₀ (Nat.cast_nonneg _) hL' 2
    nlinarith
  have hvol : Q.vol ≤ 9 / 4 * D ^ 3 := by
    unfold Box.vol; rw [hlen]
    have : (Q.L1 : ℝ) * Q.L2 ≤ 3 / 2 * D * (3 / 2 * D) := mul_le_mul hL1 hL' (Nat.cast_nonneg _) (by positivity)
    nlinarith
  have hrD : 0 < r * D := by positivity
  have hη : cstar (c n).P * (r * D) ^ (c n).P.ξ₁ ≤ c' * D ^ X.P₀.ξ₁ := by
    rw [same_cstar hP, same_ξ hP, Real.mul_rpow hr.le hD0.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrc (by positivity)
  have key := h (c n).P (c n).Df (c n).Λ (c n).r₀ (c n).Φ (2 * D) (r * D) (r * D) Q (er (c' * D ^ X.P₀.ξ₁)) (er (c' * D ^ X.P₀.ξ₁)) []
    (fun _ => 0) (strip lam) ext Graph.empty [] hP hpr.std hpr.par hpr.c11 (fun s h1 h2 => hpr.P s h1 (h2.trans hw)) (by linarith)
    (by calc 2 * D = 2 / r * (r * D) := by field_simp
          _ ≤ q * (r * D) := by gcongr) hrD le_rfl
    (by calc r * D ≤ 1 * D := by gcongr; linarith
          _ ≤ q * Q.diam := by gcongr) (fun _ h => by cases h) (by linarith) (by linarith) (by rw [hlen]; linarith)
    (ENNReal.ofReal_le_ofReal hη) (by
      apply ENNReal.ofReal_le_ofReal
      rw [same_ξ hP, Real.mul_rpow two_pos.le hD0.le, ← mul_assoc]
      have h2 : (2 : ℝ) ^ X.P₀.ξ₁ ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one 2]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hξ1.le
      have hqi : q⁻¹ ≤ c' / 2 := by rw [← inv_div]; exact inv_anti₀ (by positivity) hqc
      have : q⁻¹ * (2 : ℝ) ^ X.P₀.ξ₁ ≤ c' / 2 * 2 := mul_le_mul hqi h2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    ⟨mul_le_of_le_one_left (zero_le _) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [Real.rpow_nonneg hrD.le (-(c n).P.δ)])), le_rfl⟩
    (fun _ => by simp [n3]) (fun _ _ _ _ _ => rfl) (strip_unrestr had) (by cases ext with
      | open_ => trivial
      | cond h m => exact ⟨hfit.1, hfit.2⟩) (graphOk_empty Q) (fun i => i.elim0)
    ⟨fun _ h => (by cases h), fun _ h => (by cases h), List.Pairwise.nil, fun _ h => (by cases h), fun _ h => (by cases h)⟩ (fun _ h => by cases h)
  unfold F7 at key
  rw [Zw_strip] at key
  refine le_trans key ?_
  have hn0 : n3 (0 : Fin 3 → ℝ) = 0 := by simp [n3]
  simp only [hn0, List.map_nil, List.sum_nil]
  rw [hP.2.2.1]
  have e1 : Q.vol * (r * D) ^ (-1 + X.P₀.σ) ≤ 9 / 4 * r ^ (-1 + X.P₀.σ) * D ^ (2 + X.P₀.σ) := by
    rw [Real.mul_rpow hr.le hD0.le]
    have : D ^ (2 + X.P₀.σ) = D ^ 3 * D ^ (-1 + X.P₀.σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hD0]; congr 1; push_cast; ring
    rw [this]
    calc _ ≤ 9 / 4 * D ^ 3 * (r ^ (-1 + X.P₀.σ) * D ^ (-1 + X.P₀.σ)) := by gcongr
      _ = _ := by ring
  have e2 : 6 * Q.diam ^ 2 * (r * D) ^ X.P₀.σ ≤ 33 * r ^ X.P₀.σ * D ^ (2 + X.P₀.σ) := by
    rw [Real.mul_rpow hr.le hD0.le]
    have : D ^ (2 + X.P₀.σ) = D ^ 2 * D ^ X.P₀.σ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hD0]; congr 1
    rw [this]
    calc _ ≤ 6 * (11 / 2 * D ^ 2) * (r ^ X.P₀.σ * D ^ X.P₀.σ) := by gcongr
      _ = _ := by ring
  have e3 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hC₄.le
  apply EReal.coe_le_coe_iff.2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, mul_zero, zero_add]
  linarith

theorem hact_half (hX : FixOk X) {c : ℕ → Case} (hc : Sq rk X c) (hR : LargeH c) : ∀ᶠ n in atTop, (c n).H ≠ ⊤ →
    cstar X.P₀ / 2 * (c n).D ^ X.P₀.ξ₁ ≤ (c n).Hact.toReal ∧ er (c n).Hact.toReal = (c n).Hact := by
  have hδ : 0 < X.P₀.δ := by unfold Params.δ; linarith [hX.g11.1]
  have t := (tendsto_rpow_neg_atTop hδ).comp hc.top
  filter_upwards [t.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num), hc.top.eventually_gt_atTop 0] with n h1 hD hH
  have hP := (hc.pri n).same
  have h1' : (c n).D ^ (-X.P₀.δ) < 1 / 2 := h1
  obtain ⟨b1, b2⟩ := hc.rate n
  have hfin : (c n).Hact ≠ ⊤ := ne_top_of_le_ne_top hH b2
  refine ⟨?_, ENNReal.ofReal_toReal hfin⟩
  have b3 := ENNReal.toReal_mono hfin b1
  rw [same_δ hP, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at b3
  have b4 := ENNReal.toReal_mono hH (hR n)
  rw [same_cstar hP, same_ξ hP, ENNReal.toReal_ofReal (by have := cstar_pos X.P₀; positivity)] at b4
  have : (1 / 2) * (c n).H.toReal ≤ (1 - (c n).D ^ (-X.P₀.δ)) * (c n).H.toReal := mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  linarith

/-- Lemma F.3, first claim, from F.1 (first claim) and F.4. -/
theorem F_3a_cite (hX : FixOk X) (h1 : F_1a rk X) (h4 : F_4 rk X) : F_3a rk X := by
  obtain ⟨C₁, hC₁, h1⟩ := h1
  have hcs := cstar_pos X.P₀
  obtain ⟨C₂, hC₂, h2⟩ := F4_for_Zo hX h4 (show 0 < cstar X.P₀ / 4 by positivity)
  refine ⟨(C₁ + C₂ + cstar X.P₀ / 4) / (cstar X.P₀ / 4), by positivity, fun c hc hR hfin => ?_⟩
  have hTσ : ∀ᶠ n in atTop, (c n).D ^ (2 + X.P₀.σ) ≤ (c n).T := by
    filter_upwards [hc.top.eventually_ge_atTop 1] with n hn
    have hP := (hc.pri n).same
    have h0 : 0 < (c n).D := by linarith
    obtain ⟨a, b⟩ := TT_mono_top (c n).P (by rw [hP.2.2.2.2.2.1]; exact hX.g12.1) (c n).H h0
    refine le_trans ?_ (b ▸ a)
    rw [hP.2.1]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hX.g11.2.1, hX.g11.1])
  filter_upwards [h1 X.Cadm hX.pos.2.2.2.2.2.1 c hc hR, h2 c hc, hact_half hX hc hR, hTσ, hc.top.eventually_gt_atTop 0] with n k1 k2 k3 k4 hD Q lam ext hQ hQs had hfit
  obtain ⟨g1, g2⟩ := k3 (hfin n)
  have hP := (hc.pri n).same
  set x := (c n).D ^ X.P₀.ξ₁
  have hx : 0 < x := Real.rpow_pos_of_pos hD _
  have hU := k2 Q lam ext hQ hQs had hfit
  have hL := k1 Q lam ext hQ hQs had hfit
  unfold Case.g at hL
  rw [← g2] at hL
  obtain ⟨j, -, -⟩ := jensen_F3 (c n).P (c n).Φ ext (fun a ha => (had.1.1 a ha).1) (t := (c n).Hact.toReal) (t' := cstar X.P₀ / 4 * x) (by positivity) (by nlinarith) hU hL
  unfold E0 Case.g
  rw [same_ξ hP]
  rw [g2] at j
  set E := ZoF (c n).P (gOf (c n).Hact) 0 (c n).Φ ext Q lam (fun fl => ((nPins fl - (netCount Q lam).natAbs : ℕ) : ℝ≥0∞)) / Zo (c n).P (gOf (c n).Hact) 0 (c n).Φ ext Q lam
  have hk : 0 < cstar X.P₀ / 4 * x := by positivity
  have j2 : er (cstar X.P₀ / 4 * x) * E ≤ er ((C₁ + C₂ + cstar X.P₀ / 4) * ((c n).T + x * |(netCount Q lam : ℝ)|)) := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl).trans (j.trans (ENNReal.ofReal_le_ofReal ?_))
    have hT : 0 ≤ (c n).T := le_trans (by positivity) k4
    have a1 : C₂ * (c n).D ^ (2 + X.P₀.σ) ≤ C₂ * (c n).T := by gcongr
    have a2 : 0 ≤ x * |(netCount Q lam : ℝ)| := by positivity
    have a3 : 0 ≤ (C₁ + C₂) * (x * |(netCount Q lam : ℝ)|) := by positivity
    have a4 : 0 ≤ cstar X.P₀ / 4 * (c n).T := by positivity
    linarith
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (by simpa using hk)) (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos hk] at j2
  refine j2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  change _ = _ / x
  field_simp
  ring

/-- Lemma F.3, second claim: `EM = o(D^{-δ}T)`, with `|m| ≤ CD^{2+3σ}` from F.2 (proved). -/
theorem F_3b_cite (hX : FixOk X) (h1 : F_1a rk X) (h4 : F_4 rk X) : F_3b rk X := by
  obtain ⟨C, hC, h3⟩ := F_3a_cite hX h1 h4
  obtain ⟨C', hC', h2⟩ := F_2_proved hX
  intro c hc hR hfin e he
  have g := hX.g11
  have hξ := ξ_pos hX
  have hδσ : X.P₀.δ = X.P₀.σ / 8 := rfl
  filter_upwards [h3 c hc hR hfin, hc.top.eventually (small_pow (show 3 - 2 * X.P₀.γ - X.P₀.ξ₁ < 3 - 2 * X.P₀.γ - X.P₀.δ by linarith) C (show 0 < e / 2 by positivity)),
    hc.top.eventually (small_pow (show 2 + 3 * X.P₀.σ < 3 - 2 * X.P₀.γ - X.P₀.δ by linarith) ((C + 1) * C') (show 0 < e / 2 by positivity)),
    hc.top.eventually (small_pow (show -X.P₀.ξ₁ < -X.P₀.δ by linarith) C (show 0 < e / 2 by positivity)),
    hc.top.eventually_ge_atTop (max 1 X.P₀.B)] with n k _ k2 k3 hD Q lam ext hQ hQs had hfit
  have hP := (hc.pri n).same
  have hD1 := (le_max_left _ _).trans hD
  have hD0 : 0 < (c n).D := by linarith
  have k := k Q lam ext hQ hQs had hfit
  have hm := (h2 (c n).P (c n).H Q lam hP (by rw [hQs]; exact hD1) (by rw [hQs, hP.2.2.2.2.2.2.2.2.1]; exact (le_max_right _ _).trans hD) hQ (hc.pos n) had.1).1
  rw [hQs, hP.2.2.1] at hm
  rw [same_ξ hP] at k
  rw [same_δ hP]
  obtain ⟨a, b⟩ := TT_mono_top (c n).P (by rw [hP.2.2.2.2.2.1]; exact hX.g12.1) (c n).H hD0
  rw [b, hP.2.1] at a
  set m := (netCount Q lam).natAbs
  have hmr : |(netCount Q lam : ℝ)| = m := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hmr] at hm k
  have hg0 := gOf_nonneg (c n).Hact
  -- `M ≤ (M-|m|)₊ + |m|`
  have split : E0 (c n) ext Q lam (fun fl => (nPins fl : ℝ≥0∞)) ≤ E0 (c n) ext Q lam (fun fl => ((nPins fl - m : ℕ) : ℝ≥0∞)) + m := by
    unfold E0 Case.g
    rw [Zo_labF (c n).P hg0 (c n).Φ ext Q lam fun k => k, Zo_labF (c n).P hg0 (c n).Φ ext Q lam fun k => k - m]
    set W := fun i : Lab => er (gOf (c n).Hact ^ pinsOf i.2) * labW (c n).P 0 (PhiOnM (c n).Φ Q ext []) Q lam.wlo lam.whi lam.timed i
    have hZ : Zo (c n).P (gOf (c n).Hact) 0 (c n).Φ ext Q lam = ∑' i, W i := Zo_lab (c n).P hg0 _ _ _ _
    refine (ENNReal.div_le_div_right (?_ : _ ≤ (∑' i, W i * ((pinsOf i.2 - m : ℕ) : ℝ≥0∞)) + m * ∑' i, W i) _).trans ?_
    · rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [mul_comm (m : ℝ≥0∞), ← mul_add]
      gcongr
      exact_mod_cast (by omega : pinsOf i.2 ≤ pinsOf i.2 - m + m)
    · rw [ENNReal.add_div, hZ]
      gcongr
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right (zero_le _) ENNReal.div_self_le_one
  refine split.trans ((add_le_add k (le_of_eq (ENNReal.ofReal_natCast m).symm)).trans ?_)
  have hx : 0 < (c n).D ^ X.P₀.ξ₁ := Real.rpow_pos_of_pos hD0 _
  have hT : 0 ≤ (c n).T := le_trans (by positivity) a
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e1 : C * ((c n).T + (c n).D ^ X.P₀.ξ₁ * m) / (c n).D ^ X.P₀.ξ₁ + m = C * (c n).D ^ (-X.P₀.ξ₁) * (c n).T + (C + 1) * m := by
    rw [Real.rpow_neg hD0.le]; field_simp; ring
  rw [e1]
  have e2 : C * (c n).D ^ (-X.P₀.ξ₁) * (c n).T ≤ e / 2 * (c n).D ^ (-X.P₀.δ) * (c n).T := mul_le_mul_of_nonneg_right k3 hT
  have e3 : (C + 1) * m ≤ e / 2 * (c n).D ^ (-X.P₀.δ) * (c n).T := by
    calc (C + 1) * (m : ℝ) ≤ (C + 1) * (C' * (c n).D ^ (2 + 3 * X.P₀.σ)) := by gcongr
      _ = (C + 1) * C' * (c n).D ^ (2 + 3 * X.P₀.σ) := by ring
      _ ≤ e / 2 * (c n).D ^ (3 - 2 * X.P₀.γ - X.P₀.δ) := k2
      _ = e / 2 * (c n).D ^ (-X.P₀.δ) * (c n).D ^ (3 - 2 * X.P₀.γ) := by rw [mul_assoc, ← Real.rpow_add hD0]; congr 2; ring
      _ ≤ _ := by gcongr; exact a
  linarith

theorem F_3_cite (hX : FixOk X) (h1 : F_1a rk X) (h4 : F_4 rk X) : F_3 rk X := ⟨F_3a_cite hX h1 h4, F_3b_cite hX h1 h4⟩

#print axioms jensen_F3
#print axioms pins_ge
#print axioms F_3_cite
end FH
