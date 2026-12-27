/-
FH.PD_B3: **labels to letters: `B3S` is a theorem** (`B3S_of`, for `0 ≤ g`, `0 < ε` not needed): for one valid marked configuration the integral of the path model `pmB` with its marks and the veto is `e^{-vνV}·g^{pins}·WP`. With `one_conf`: (A20) before the splitting into connected families (`one_conf'`), without named premises. No axioms, no `sorry`.
-/
import FH.PD_Mes
import FH.PD_Red
open MeasureTheory FH.C FH.AR FH.HI FH.PA FH.PB FHG
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.PD
lemma flat1 {α : Type} : ∀ (n : ℕ) (f : Fin n → α), (List.ofFn fun i => [f i]).flatten = List.ofFn f
  | 0, f => by simp
  | n+1, f => by rw [List.ofFn_succ, List.flatten_cons, flat1 n fun i => f i.succ, List.ofFn_succ]; rfl
lemma oc_sm {Ev K : Type} (f : Ev → K → Option K) (k : ℝ) (φ : K → ℝ) : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ev) (α : K) (T : ℝ), oc (fun α => k * φ α) f n ts ev α T = k * oc φ f n ts ev α T
  | 0, _, _, _, _ => by unfold oc; ring
  | n+1, ts, ev, α, T => by
    unfold oc; rw [oc_sm f k φ n]
    have : ∀ o : Option K, ao (fun α => k * φ α) o = k * ao φ o := fun o => by cases o <;> simp [ao]
    rw [this]; ring
section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
variable (y : FHG.Fld) (g : ℝ)
/-- real density at real fields -/
def taR : Ac d → ℝ | .inl e => Real.exp (dsp y e.1) * (1 + y.s * FHG.skw y.hor e.1) | .inr _ => 1
def wR (ω : Hs d) : ℝ := (∏ i, taR d y (ω.1.2.2 i)) * Real.exp (y.v * (ocR J ω (fun _ _ => True) - P.ν * (d ^ 2 * J)))
lemma wT_wR (hy : y.hor = hor) (ω : Hs d) : wT P hor J (FH.W.cx y) ω = ((wR P d J y ω : ℝ) : ℂ) := by
  subst hy
  have t : ∀ a : Ac d, ta y.hor (FH.W.cx y) a = ((taR d y a : ℝ) : ℂ) := fun a => by
    cases a with
    | inl e => exact ta_rt P y 0 e
    | inr p => exact Complex.ofReal_one.symm
  unfold wT wR; simp only [t]; push_cast; rfl
lemma cA_eq (a : Ac d) : cA P g y a = am P g a * taR d y a := by
  cases a with
  | inl e => exact mul_assoc _ _ _
  | inr p => exact (mul_one _).symm
include P in
lemma taR_nn (hs : |y.s| ≤ 1 / 2) (a : Ac d) : 0 ≤ taR d y a := by
  cases a with
  | inl e =>
    have h := rt_nonneg P (zero_le_one' ℝ) y hs (evo_mem.mp e.2)
    have q : 0 < amplitude P 1 e.1 := by have := P.hτ; cases e.1 <;> unfold amplitude <;> positivity
    have h : 0 ≤ amplitude P 1 e.1 * Real.exp (dsp y e.1) * (1 + y.s * FHG.skw y.hor e.1) := h
    rw [mul_assoc] at h; exact nonneg_of_mul_nonneg_right h q
  | inr p => exact zero_le_one
lemma am_nn (hg : 0 ≤ g) (a : Ac d) : 0 ≤ am P g a := by
  have := P.hτ
  cases a with
  | inl e => show 0 ≤ amplitude P g e.1; cases e.1 <;> unfold amplitude <;> positivity
  | inr p => show 0 ≤ if _ then g else 1; split_ifs; exacts [hg, zero_le_one]
/-- a pin letter has one site: one factor `g` -/
lemma am_prod (v : (𝐘).V) : ∏ x ∈ (𝐘).X v.1, cA P g y (mkA b ε hor v x) = if Lt.src v.1 = 0 then 1 else g := by
  have e : ∀ x, cA P g y (mkA b ε hor v x) = if Lt.src v.1 ≠ 0 then g else 1 := fun x => rfl
  simp only [e, Finset.prod_const]
  by_cases h : Lt.src v.1 = 0
  · rw [if_neg (not_not.2 h), if_pos h, one_pow]
  · rw [if_pos h, if_neg h]
    have c : ((𝐘).X v.1).card = 1 := by
      obtain ⟨l, w⟩ := v
      rcases l with a | p | e | p | p | p | p | p
      all_goals first | exact absurd rfl h | exact Finset.card_singleton _
    rw [c, pow_one]
/-! ## one component -/
section run
variable (θ : (Ysy b ε hor d).Ω) {n : ℕ} (ev : Fin n → EvT d) (t : Fin n → ℝ)
/-- free events and vertices in the order of time -/
abbrev Mt : List (ℝ × ItY b ε hor (d := d)) := mrg (inj Sum.inl (lst t ev)) θ.1.1 θ.2 fun k : Fin θ.1.1 => (.inr (θ.1.2.1 k) : ItY b ε hor (d := d))
lemma inj_lst : inj (Sum.inl : EvT d → ItY b ε hor (d := d)) (lst t ev) = lst t fun i => .inl (ev i) := by unfold inj; rw [List.map_ofFn]; rfl
variable {θ} {t} (hθ : θ.2 ∈ Simp θ.1.1 J) (ht : t ∈ Simp n J) (hne : ∀ i k, t i ≠ θ.2 k)
include hθ ht hne
lemma Mt_inc : Inc (Mt b ε hor d θ ev t) := by
  refine mrg_inc (by rw [inj_lst]; exact lst_inc ht.2 _) _ _ _ hθ.2 fun q hq i => ?_
  rw [inj_lst] at hq; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq; exact hne j i
omit hθ ht hne in
lemma Mt_mem (q : ℝ × ItY b ε hor (d := d)) : q ∈ Mt b ε hor d θ ev t ↔ (∃ i, q = (t i, .inl (ev i))) ∨ ∃ k, q = (θ.2 k, .inr (θ.1.2.1 k)) := by
  rw [(mrg_perm _ _ _ _).mem_iff, List.mem_append, inj_lst, List.mem_ofFn, List.mem_ofFn]
  exact or_congr (exists_congr fun i => eq_comm) (exists_congr fun i => eq_comm)
omit hθ ht hne in
lemma Mt_Vx : Vx b ε hor (Mt b ε hor d θ ev t) θ.1.2.1 θ.2 := fun s w => by
  rw [Mt_mem]
  constructor
  · rintro (⟨i, h⟩ | ⟨k, h⟩)
    · simp at h
    · simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact ⟨k, h⟩
  · rintro ⟨k, rfl, rfl⟩; exact .inr ⟨k, rfl⟩
lemma hc_L (α : KT d) : hc (unB (mkB b ε hor d J (θ, false))) α ev t = mkH α (exL b ε hor (Mt b ε hor d θ ev t)) := by
  unfold hc; rw [skt_ex b ε hor (Mt_inc b ε hor d J ev hθ ht hne)]
  rw [exL_eq]
  refine List.Perm.trans ?_ (List.Perm.flatMap_right _ (mrg_perm _ _ _ _).symm)
  rw [List.flatMap_append, ← exL_eq b ε hor (lst θ.2 _)]
  refine List.Perm.append ?_ (unB_ex b ε hor J θ false hθ)
  rw [inj_lst]; refine List.Perm.of_eq ?_
  show _ = List.flatMap _ (List.ofFn _)
  rw [List.flatMap_def, List.map_ofFn]; exact (flat1 _ _).symm
omit hθ ht hne in
lemma L_mem (a : ℝ × Ac d) : a ∈ exL b ε hor (Mt b ε hor d θ ev t) ↔ (∃ i, a = (t i, .inl (ev i))) ∨ ∃ k, ∃ x ∈ (𝐘).X (θ.1.2.1 k).1, a = (θ.2 k, mkA b ε hor (θ.1.2.1 k) x) := by
  rw [exL_eq, List.mem_flatMap]
  constructor
  · rintro ⟨q, hq, ha⟩
    rcases (Mt_mem b ε hor d ev q).1 hq with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · exact .inl ⟨i, List.mem_singleton.1 ha⟩
    · exact .inr ⟨k, (mem_mb b ε hor).1 ha⟩
  · rintro (⟨i, rfl⟩ | ⟨k, h⟩)
    · exact ⟨_, (Mt_mem b ε hor d ev _).2 (.inl ⟨i, rfl⟩), List.mem_singleton.2 rfl⟩
    · exact ⟨_, (Mt_mem b ε hor d ev _).2 (.inr ⟨k, rfl⟩), (mem_mb b ε hor).2 h⟩
lemma L_pw : ∀ i j : Fin (exL b ε hor (Mt b ε hor d θ ev t)).length, i < j → Rl' ((exL b ε hor (Mt b ε hor d θ ev t)).get i) ((exL b ε hor (Mt b ε hor d θ ev t)).get j) :=
  fun i j h => List.pairwise_iff_get.1 (exL_pw b ε hor (Mt_inc b ε hor d J ev hθ ht hne)) i j h
omit hθ ht hne in
lemma key_le {a a' : ℝ × Ac d} (h : key a < key a') : a.1 ≤ a'.1 := (Prod.Lex.toLex_lt_toLex.1 h).elim le_of_lt fun h => h.1.le
lemma L_mkd (α : KT d) : Mkd b ε hor J θ (mkH α (exL b ε hor (Mt b ε hor d θ ev t))) := by
  have m := fun i : Fin (exL b ε hor (Mt b ε hor d θ ev t)).length => (L_mem b ε hor d ev _).1 (List.get_mem _ i)
  refine ⟨fun i h => ?_, fun k x hx => ?_, fun i k h => ?_, fun i j h => key_le d (L_pw b ε hor d J ev hθ ht hne i j h).1, fun i => ?_⟩
  · rcases m i with ⟨j, e⟩ | ⟨k, x, hx, e⟩
    · have h : isMk ((exL b ε hor (Mt b ε hor d θ ev t)).get i).2 = true := h
      rw [e] at h; cases h
    · exact ⟨k, x, hx, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · obtain ⟨i, e⟩ := List.mem_iff_get.1 ((L_mem b ε hor d ev _).2 (.inr ⟨k, x, hx, rfl⟩))
    exact ⟨i, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rcases m i with ⟨j, e⟩ | ⟨k', x, hx, e⟩
    · rw [show (mkH α (exL b ε hor (Mt b ε hor d θ ev t))).2 i = t j from congrArg Prod.fst e]; exact hne j k
    · have h : isMk ((exL b ε hor (Mt b ε hor d θ ev t)).get i).2 = false := h
      rw [e] at h; cases h
  · show 0 < ((exL b ε hor (Mt b ε hor d θ ev t)).get i).1 ∧ ((exL b ε hor (Mt b ε hor d θ ev t)).get i).1 < J
    rcases m i with ⟨j, e⟩ | ⟨k', x, hx, e⟩
    · rw [e]; exact ht.1 j
    · rw [e]; exact hθ.1 k'
omit hθ ht hne in
lemma uo_tch {a : Ac d} {u : Pl d × Letter × Letter} (h : u ∈ uo a) : tch a u.1 := by
  unfold tch tu; rw [Option.isSome_map]
  exact List.find?_isSome.2 ⟨u, h, by simp⟩
lemma L_can (α : KT d) : Can J (mkH α (exL b ε hor (Mt b ε hor d θ ev t))) := by
  have pw := L_pw b ε hor d J ev hθ ht hne
  refine ⟨fun i j h => (pw i j h).1, (L_mkd b ε hor d J ev hθ ht hne α).h5, fun i => ?_, fun i j h e u hu w hw q => ?_⟩
  · show gd ((exL b ε hor (Mt b ε hor d θ ev t)).get i).2
    rcases (L_mem b ε hor d ev _).1 (List.get_mem _ i) with ⟨j, e⟩ | ⟨k', x, hx, e⟩
    · rw [e]; trivial
    · rw [e]; exact ⟨_, _, _, _, rfl⟩
  · have a1 := uo_tch d hu; have a2 := uo_tch d hw
    rcases lt_or_gt_of_ne h with h | h
    · exact (pw i j h).2 e u.1 a1 (q ▸ a2)
    · exact (pw j i h).2 e.symm w.1 a2 (q ▸ a1)
lemma L_tm : Tm' (exL b ε hor (Mt b ε hor d θ ev t)).length (fun i => ((exL b ε hor (Mt b ε hor d θ ev t)).get i).1) (fun i => ((exL b ε hor (Mt b ε hor d θ ev t)).get i).2) :=
  ⟨fun i j h => (lt_or_eq_of_le h).elim (fun h => key_le d (L_pw b ε hor d J ev hθ ht hne i j h).1) fun h => by rw [h], fun i j h e x h1 h2 => (L_pw b ε hor d J ev hθ ht hne i j h).2 e x h1 h2⟩
open Classical in
/-- **density of a component** -/
lemma L_wt (hg : 0 ≤ g) (α : KT d) : (if cls J (mkH α (exL b ε hor (Mt b ε hor d θ ev t))) then
      er ((∏ i, am P g ((mkH α (exL b ε hor (Mt b ε hor d θ ev t))).1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J (mkH α (exL b ε hor (Mt b ε hor d θ ev t))) fun _ _ => True)) * er (wR P d J y (mkH α (exL b ε hor (Mt b ε hor d θ ev t)))) else 0) =
    er (Real.exp (-(y.v * P.ν * FHG.tvol d J))) * er (go stA (cA P g y) (aA P y) (exL b ε hor (Mt b ε hor d θ ev t)) 0 α J α) := by
  set L := exL b ε hor (Mt b ε hor d θ ev t) with hL
  let ts : Fin L.length → ℝ := fun i => (L.get i).1
  let ea : Fin L.length → Ac d := fun i => (L.get i).2
  have tm : Tm' L.length ts ea := L_tm b ε hor d J ev hθ ht hne
  have t5 : ∀ i, 0 < ts i ∧ ts i < J := (L_mkd b ε hor d J ev hθ ht hne α).h5
  have e0 : go stA (cA P g y) (aA P y) L 0 α J α = if rn stA L.length ea α = some α then we (aA P y) stA (cA P g y) L.length ts ea α J else 0 := by
    rw [← go_lst]; congr 1; exact (List.ofFn_get L).symm
  have c0 : cls J (mkH α L) ↔ rn stA L.length ea α = some α := by
    rw [rn_Wa _ ts ea α tm]
    have c1 : Cons (mkH α L) (fun _ _ => True) ↔ Ca L.length ts ea α := by
      constructor
      · intro H i x p hp; rw [← vm_Wa]; exact H i x p hp trivial
      · intro H i x p hp _; exact (vm_Wa L.length ts ea α x _).trans (H i x p hp)
    have c2 : (∀ x, vl (mkH α L) x J = α x) ↔ (Wa L.length ts ea α fun _ => True) = α := by
      rw [funext_iff]; refine forall_congr' fun x => ?_
      rw [show vl (mkH α L) x J = _ from vl_Wa L.length ts ea α x J, Wa_congr (D2 := fun _ => True) fun i _ => iff_true_intro (t5 i).2.le]
    show (Cons (mkH α L) (fun _ _ => True) ∧ ∀ x, vl (mkH α L) x J = α x) ↔ _
    rw [c1, c2]; split_ifs with c
    · simp [c]
    · simp [c]
  rw [e0]
  by_cases h : rn stA L.length ea α = some α
  · rw [if_pos h, if_pos (c0.2 h)]
    have c : Ca L.length ts ea α := by by_contra c; rw [rn_Wa _ ts ea α tm, if_neg c] at h; cases h
    have o : ocR J (mkH α L) (fun _ _ => True) = oc cn stA L.length ts ea α J := by
      rw [← oc_Wa _ ts ea α J tm (fun i => ⟨(t5 i).1, (t5 i).2.le⟩) (Nat.cast_nonneg J) c]
      unfold ocR; simp only [if_true]
      exact Finset.sum_congr rfl fun x _ => by simp only [show ∀ s, vl (mkH α L) x s = _ from fun s => vl_Wa L.length ts ea α x s]
    have a0 : 0 ≤ ∏ i, am P g ((mkH α L).1.2.2 i) := Finset.prod_nonneg fun i _ => am_nn P d g hg _
    show ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    unfold we wR; rw [o]
    have o1 : oc (aA P y) stA L.length ts ea α J = -(P.τ * P.μ + y.v) * oc cn stA L.length ts ea α J := oc_sm stA _ cn _ ts ea α J
    rw [o1]; simp only [cA_eq P d y g, Finset.prod_mul_distrib]
    have tv : FHG.tvol d J = (d:ℝ) ^ 2 * J := rfl
    rw [tv]
    set o2 := oc cn stA L.length ts ea α J
    have ex : Real.exp (P.τ * P.μ * o2) * Real.exp (y.v * (o2 - P.ν * (d ^ 2 * J))) = Real.exp (-(y.v * P.ν * (d ^ 2 * J))) * Real.exp (-(-(P.τ * P.μ + y.v) * o2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    show (∏ i, am P g (ea i)) * _ * ((∏ i, taR d y (ea i)) * _) = _
    linear_combination ((∏ i, am P g (ea i)) * ∏ i, taR d y (ea i)) * ex
  · rw [if_neg h, if_neg fun k => h (c0.1 k)]; simp [er]
/-- the word has the proxy at the failed sites -/
def okA (η : Msk d b) (α : KT d) : Prop := ∀ x : Sl d, η x ≠ none → α x = .e
lemma L_V0 (α : KT d) : V0 b ε hor θ (mkH α (exL b ε hor (Mt b ε hor d θ ev t))) ↔ Vet b ε hor (Mt b ε hor d θ ev t) θ.1.2.2 ∧ okA b d θ.1.2.2 α := by
  refine and_congr ?_ Iff.rfl
  have hf : ∀ r e, (r, (.inl e : ItY b ε hor (d := d))) ∈ Mt b ε hor d θ ev t → ∃ i, r = t i ∧ e = ev i := fun r e h => by
    rcases (Mt_mem b ε hor d ev _).1 h with ⟨i, h⟩ | ⟨k, h⟩
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact ⟨i, h⟩
    · simp at h
  rw [Vet_iff b ε hor (Mt_inc b ε hor d J ev hθ ht hne) (Mt_Vx b ε hor d ev) hθ.2 θ.1.2.2 fun r e h k q => by obtain ⟨i, rfl, -⟩ := hf r e h; exact hne i k q.symm]
  constructor
  · intro H r e h x hx
    obtain ⟨i, rfl, rfl⟩ := hf r e h
    obtain ⟨j, e⟩ := List.mem_iff_get.1 ((L_mem b ε hor d ev (t i, .inl (ev i))).2 (.inl ⟨i, rfl⟩))
    have := H j x (by show isMk ((exL b ε hor (Mt b ε hor d θ ev t)).get j).2 = false; rw [e]; rfl) (by show tch ((exL b ε hor (Mt b ε hor d θ ev t)).get j).2 x; rw [e]; exact hx)
    rwa [show (mkH α (exL b ε hor (Mt b ε hor d θ ev t))).2 j = t i from congrArg Prod.fst e] at this
  · intro H j x h1 h2
    have h1 : isMk ((exL b ε hor (Mt b ε hor d θ ev t)).get j).2 = false := h1
    have h2 : tch ((exL b ε hor (Mt b ε hor d θ ev t)).get j).2 x := h2
    show stt θ ((exL b ε hor (Mt b ε hor d θ ev t)).get j).1 x = none
    rcases (L_mem b ε hor d ev _).1 (List.get_mem _ j) with ⟨i, e⟩ | ⟨k', z, hz, e⟩
    · rw [e] at h2 ⊢; exact H (t i) (ev i) ((Mt_mem b ε hor d ev _).2 (.inl ⟨i, rfl⟩)) x h2
    · rw [e] at h1; cases h1
open Classical in
/-- **letters = labels, with the veto** -/
lemma L_lab (hD : D.Good) (hτ : P.τ = D.τ) (vd : Valid true θ) (γ : Sl d → b.Λ) (hγ : mk (Y := 𝐘) γ = θ.1.2.2) :
    (if Vet b ε hor (Mt b ε hor d θ ev t) θ.1.2.2 then go stA (cA P g y) (aA P y) (exL b ε hor (Mt b ε hor d θ ev t)) 0 (lp b γ) J (lp b γ) else 0) =
      (∏ k, if Lt.src (θ.1.2.1 k).1 = 0 then 1 else g) * go (Fst b ε hor) (Cst b ε hor P g y) (aL b P.μ y) (Mt b ε hor d θ ev t) 0 γ J γ := by
  have i0 := Mt_inc b ε hor d J ev hθ ht hne
  have v0 := Mt_Vx b ε hor d (θ := θ) ev (t := t)
  have se : stk (Y := 𝐘) θ.1.2.1 θ.1.2.2 θ.1.1 = θ.1.2.2 := vd.seam
  have c := core b ε hor P g y hD hτ (J:ℝ) γ (Mt b ε hor d θ ev t) 0 γ (by rw [hγ]; exact VM_of b ε hor i0 v0 hθ.2 _ vd.inp) (by rw [hγ, mrun_all b ε hor i0 v0 hθ.2, se])
  rw [hγ] at c; rw [c]
  let κ : ItY b ε hor (d := d) → ℝ := fun z => z.elim (fun _ => 1) fun w => if Lt.src w.1 = 0 then 1 else g
  have e : C2 b ε hor P g y = fun z => κ z * Cst b ε hor P g y z := funext fun z => by
    cases z with
    | inl e => exact (one_mul _).symm
    | inr w => exact (am_prod b ε P hor d y g w).trans (mul_one _).symm
  rw [e, go_sc]; congr 1
  rw [((mrg_perm _ _ _ _).map _).prod_eq, List.map_append, List.prod_append, inj_lst, List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn]
  show (∏ i : Fin n, (1:ℝ)) * _ = _
  rw [Finset.prod_const_one, one_mul]; rfl
end run
/-! ## the sum over the words -/
open Classical in
/-- labels from letters and the failed labels at time 0 -/
def gam (η : Msk d b) (α : KT d) : Sl d → b.Λ := fun x => (η x).elim (b.lab (α x)) id
lemma gam_mk {η : Msk d b} (hf : ∀ x l, η x = some l → b.succ l = false) (α : KT d) : mk (Y := 𝐘) (gam b d η α) = η := by
  funext x; show mask (Y := 𝐘) ((η x).elim (b.lab (α x)) id) = η x
  cases h : η x with
  | none => exact (msk_n b ε hor (d := d)).2 (succ_lab b _)
  | some l => show (if b.succ l = true then none else some l) = some l; rw [if_neg (by rw [hf x l h]; simp)]
lemma gam_lp {η : Msk d b} (hf : ∀ x l, η x = some l → b.succ l = false) {α : KT d} (h : okA b d η α) : lp b (gam b d η α) = α := by
  funext x; show b.prox ((η x).elim (b.lab (α x)) id) = α x
  cases k : η x with
  | none => exact prox_lab b _
  | some l => show b.prox l = α x; rw [prox_f b (by rw [hf x l k]; simp), h x (by rw [k]; simp)]
lemma lp_ok (γ : Sl d → b.Λ) : okA b d (mk (Y := 𝐘) γ) (lp b γ) := fun x h => prox_f b fun s => h ((msk_n b ε hor (d := d)).2 s)
lemma gam_inv (γ : Sl d → b.Λ) : gam b d (mk (Y := 𝐘) γ) (lp b γ) = γ := by
  funext x; show ((mask (Y := 𝐘) (γ x)).elim (b.lab (b.prox (γ x))) id) = γ x
  by_cases s : b.succ (γ x) = true
  · rw [(msk_n b ε hor (d := d)).2 s]; exact lab_prox b s
  · have : mask (Y := 𝐘) (γ x) = some (γ x) := if_neg s
    rw [this]; rfl
open Classical in
/-- the density with the veto -/
def Hw (θ : (Ysy b ε hor d).Ω) (ω : Hs d) : ℝ≥0∞ := if V0 b ε hor θ ω then er (wR P d J y ω) else 0
lemma stt_nm (θ : (Ysy b ε hor d).Ω) (x : Sl d) : MeasurableSet {s : ℝ | stt θ s x = none} := by
  classical
  refine set_fac (v := fun s : ℝ => fun k => decide (θ.2 k ≤ s)) (measurable_pi_lambda _ fun k => dec_m (measurableSet_le measurable_const measurable_id)) fun s s' e => ?_
  simp only [funext_iff, decide_eq_decide] at e
  have : Nt θ.2 s = Nt θ.2 s' := by unfold Nt; simp only [e]
  unfold stt; rw [this]
lemma V0_meas (θ : (Ysy b ε hor d).Ω) : MeasurableSet {ω : Hs d | V0 b ε hor θ ω} := by
  refine hs_set fun c => MeasurableSet.inter (s₁ := {t : Fin c.1 → ℝ | ∀ i x, isMk (c.2.2 i) = false → tch (c.2.2 i) x → stt θ (t i) (x : Sl d) = none}) ?_ (MeasurableSet.const (∀ x : Sl d, θ.1.2.2 x ≠ none → c.2.1 x = .e))
  have : {t : Fin c.1 → ℝ | ∀ i x, isMk (c.2.2 i) = false → tch (c.2.2 i) x → stt θ (t i) (x : Sl d) = none} = ⋂ i, ⋂ x : Pl d, ⋂ (_ : isMk (c.2.2 i) = false), ⋂ (_ : tch (c.2.2 i) x), {t | stt θ (t i) (x : Sl d) = none} := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_iInter]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (measurable_pi_apply (X := fun _ : Fin c.1 => ℝ) i) (stt_nm b ε hor d θ x : MeasurableSet {s : ℝ | stt θ s x = none})
lemma wR_meas : Measurable (wR P d J y) := (nm_meas fun c => ∏ i, taR d y (c.2.2 i)).mul (Real.measurable_exp.comp ((ocR_meas.sub_const _).const_mul _))
lemma Hw_meas (θ : (Ysy b ε hor d).Ω) : Measurable (Hw b ε P hor d J y θ) := by
  classical
  exact Measurable.ite (V0_meas b ε hor d θ) (ENNReal.measurable_ofReal.comp (wR_meas P d J y)) measurable_const
lemma Mkd_meas (θ : (Ysy b ε hor d).Ω) : MeasurableSet {ω : Hs d | Mkd b ε hor J θ ω} := by
  classical
  refine hs_set fun c => ?_
  refine set_fac (β := (Fin c.1 → Fin θ.1.1 → Bool) × (Fin c.1 → Fin c.1 → Bool) × (Fin c.1 → Bool)) (v := fun t : Fin c.1 → ℝ => (fun i k => decide (t i = θ.2 k), fun i j => decide (t i ≤ t j), fun i => decide (0 < t i ∧ t i < (J:ℝ))))
    ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k => dec_m (p := fun t : Fin c.1 → ℝ => t i = θ.2 k) (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)).prodMk
      ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => dec_m (p := fun t : Fin c.1 → ℝ => t i ≤ t j) (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))).prodMk
      (measurable_pi_lambda _ fun i => dec_m (p := fun t : Fin c.1 → ℝ => 0 < t i ∧ t i < (J:ℝ)) ((measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const))))) ?_
  have key : ∀ t t' : Fin c.1 → ℝ, (∀ i k, t i = θ.2 k ↔ t' i = θ.2 k) → (∀ i j, t i ≤ t j ↔ t' i ≤ t' j) → (∀ i, (0 < t i ∧ t i < J) ↔ (0 < t' i ∧ t' i < J)) → Mkd b ε hor J θ (⟨c, t⟩ : Hs d) → Mkd b ε hor J θ (⟨c, t'⟩ : Hs d) := fun t t' a q e h =>
    ⟨fun i k => let ⟨j, x, h1, h2, h3⟩ := h.h1 i k; ⟨j, x, h1, (a i j).1 h2, h3⟩, fun k x hx => let ⟨i, h1, h2⟩ := h.h2 k x hx; ⟨i, (a i k).1 h1, h2⟩, fun i k m z => h.h3 i k m ((a i k).2 z), fun i j l => (q i j).1 (h.h4 i j l), fun i => (e i).1 (h.h5 i)⟩
  intro t t' e
  simp only [Prod.mk.injEq, funext_iff, decide_eq_decide] at e
  exact ⟨key t t' e.1 e.2.1 e.2.2, key t' t (fun i j => (e.1 i j).symm) (fun i j => (e.2.1 i j).symm) fun i => (e.2.2 i).symm⟩
lemma ae_good (θ : (Ysy b ε hor d).Ω) (n : ℕ) : ∀ᵐ t ∂(volume : Measure (Fin n → ℝ)).restrict (Simp n J), t ∈ Simp n J ∧ ∀ i k, t i ≠ θ.2 k := by
  have h : ∀ᵐ t : Fin n → ℝ, ∀ k i, t i ≠ θ.2 k := ae_all_iff.2 fun k => hit_null n (θ.2 k)
  filter_upwards [ae_restrict_mem (simp_meas n (J:ℝ)), ae_restrict_of_ae h] with t h1 h2 using ⟨h1, fun i k => h2 k i⟩
/-- the histories of `μ_G` carry exactly the marks of the configuration -/
lemma ae_mkd {θ : (Ysy b ε hor d).Ω} (hθ : θ.2 ∈ Simp θ.1.1 J) : ∀ᵐ ω : HB d J ∂muB P J g (mkB b ε hor d J (θ, false)), Mkd b ε hor J θ ω.1 := by
  classical
  have m := Mkd_meas b ε hor d J θ
  have mI : Measurable ({ω : Hs d | Mkd b ε hor J θ ω}ᶜ.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator m.compl
  have z := muB_lint P g (mkB b ε hor d J (θ, false)) mI
  have z0 : ∫⁻ ω : HB d J, ({ω : Hs d | Mkd b ε hor J θ ω}ᶜ.indicator fun _ => (1 : ℝ≥0∞)) ω.1 ∂muB P J g (mkB b ε hor d J (θ, false)) = 0 := by
    rw [z]
    refine Finset.sum_eq_zero fun α _ => ENNReal.tsum_eq_zero.2 fun n => Finset.sum_eq_zero fun ev _ => ?_
    refine (lintegral_congr_ae ((ae_good b ε hor d J θ n).mono fun t ht => ?_)).trans lintegral_zero
    dsimp only
    rw [hc_L b ε hor d J ev hθ ht.1 ht.2 α, Set.indicator_of_notMem (show mkH α (exL b ε hor (Mt b ε hor d θ ev t)) ∉ {ω : Hs d | Mkd b ε hor J θ ω}ᶜ from fun h => h (L_mkd b ε hor d J ev hθ ht.1 ht.2 α)), mul_zero, ite_self]
  have := (lintegral_eq_zero_iff (mI.comp measurable_subtype_coe)).1 z0
  filter_upwards [this] with ω h
  by_contra k
  have h : ({ω : Hs d | Mkd b ε hor J θ ω}ᶜ.indicator fun _ => (1 : ℝ≥0∞)) ω.1 = 0 := h
  rw [Set.indicator_of_mem (show ω.1 ∈ {ω : Hs d | Mkd b ε hor J θ ω}ᶜ from k)] at h; exact one_ne_zero h
/-- number of pins as a power of `g` -/
def gR (θ : (Ysy b ε hor d).Ω) : ℝ := ∏ k, if Lt.src (θ.1.2.1 k).1 = 0 then 1 else g
lemma gR_nn (hg : 0 ≤ g) (θ : (Ysy b ε hor d).Ω) : 0 ≤ gR b ε hor d g θ := Finset.prod_nonneg fun k _ => by split_ifs; exacts [zero_le_one, hg]
open Classical in
lemma Hw_int (hD : D.Good) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) (hg : 0 ≤ g) (hs : |y.s| ≤ 1 / 2) {θ : (Ysy b ε hor d).Ω} (vd : Valid true θ) (hθ : θ.2 ∈ Simp θ.1.1 J) {W : ℝ}
    (hW : ENNReal.ofReal W = ∑ α : Sl d → b.Λ, if mk (Y := 𝐘) α = θ.1.2.2 then
        PM J fun l : List (ℝ × EvT d) => ENNReal.ofReal (go (Fst b ε hor) (Cst b ε hor P g y) (aL b P.μ y) (mrg (inj Sum.inl l) θ.1.1 θ.2 fun k => .inr (θ.1.2.1 k)) 0 α J α) else 0) :
    ∫⁻ ω : HB d J, Hw b ε P hor d J y θ ω.1 ∂muB P J g (mkB b ε hor d J (θ, false)) = er (Real.exp (-(y.v * P.ν * FHG.tvol d J)) * gR b ε hor d g θ * W) := by
  have hf : ∀ x l, θ.1.2.2 x = some l → b.succ l = false := vd.fail
  set K := Real.exp (-(y.v * P.ν * FHG.tvol d J)) with hK
  have K0 : 0 ≤ K := (Real.exp_pos _).le
  have term : ∀ (α : KT d) (n : ℕ) (ev : Fin n → EvT d), (∫⁻ t in Simp n J, if Can J (hc (unB (mkB b ε hor d J (θ, false))) α ev t) ∧ cls J (hc (unB (mkB b ε hor d J (θ, false))) α ev t) then
      er ((∏ i, am P g ((hc (unB (mkB b ε hor d J (θ, false))) α ev t).1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J (hc (unB (mkB b ε hor d J (θ, false))) α ev t) fun _ _ => True)) * Hw b ε P hor d J y θ (hc (unB (mkB b ε hor d J (θ, false))) α ev t) else 0) =
      if okA b d θ.1.2.2 α then er (K * gR b ε hor d g θ) * ∫⁻ t in Simp n J, ENNReal.ofReal (go (Fst b ε hor) (Cst b ε hor P g y) (aL b P.μ y) (Mt b ε hor d θ ev t) 0 (gam b d θ.1.2.2 α) J (gam b d θ.1.2.2 α)) else 0 := fun α n ev => by
    have pt : ∀ t, t ∈ Simp n (J:ℝ) ∧ (∀ i k, t i ≠ θ.2 k) → (if Can J (hc (unB (mkB b ε hor d J (θ, false))) α ev t) ∧ cls J (hc (unB (mkB b ε hor d J (θ, false))) α ev t) then
        er ((∏ i, am P g ((hc (unB (mkB b ε hor d J (θ, false))) α ev t).1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J (hc (unB (mkB b ε hor d J (θ, false))) α ev t) fun _ _ => True)) * Hw b ε P hor d J y θ (hc (unB (mkB b ε hor d J (θ, false))) α ev t) else 0) =
        if okA b d θ.1.2.2 α then er (K * gR b ε hor d g θ) * ENNReal.ofReal (go (Fst b ε hor) (Cst b ε hor P g y) (aL b P.μ y) (Mt b ε hor d θ ev t) 0 (gam b d θ.1.2.2 α) J (gam b d θ.1.2.2 α)) else 0 := fun t ht => by
      rw [hc_L b ε hor d J ev hθ ht.1 ht.2 α]
      have w := L_wt b ε P hor d J y g ev hθ ht.1 ht.2 hg α
      have v := L_V0 b ε hor d J ev hθ ht.1 ht.2 α
      have cn := L_can b ε hor d J ev hθ ht.1 ht.2 α
      unfold Hw
      by_cases o : okA b d θ.1.2.2 α
      · have l := L_lab b ε P hor d J y g ev hθ ht.1 ht.2 hD hτ vd (gam b d θ.1.2.2 α) (gam_mk b ε hor d hf α)
        rw [gam_lp b d hf o] at l
        rw [if_pos o]
        by_cases ve : Vet b ε hor (Mt b ε hor d θ ev t) θ.1.2.2
        · rw [if_pos ve] at l
          simp only [if_pos (v.2 ⟨ve, o⟩), cn, true_and]
          rw [w, l]
          show ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
          rw [← ENNReal.ofReal_mul K0, ← ENNReal.ofReal_mul (mul_nonneg K0 (gR_nn b ε hor d g hg θ)), mul_assoc K]; rfl
        · rw [if_neg ve] at l
          simp only [if_neg fun q => ve (v.1 q).1, mul_zero, ite_self]
          show 0 = ENNReal.ofReal _ * ENNReal.ofReal _
          rw [← ENNReal.ofReal_mul (mul_nonneg K0 (gR_nn b ε hor d g hg θ)), mul_assoc K]
          have l : 0 = gR b ε hor d g θ * _ := l
          rw [← l, mul_zero, ENNReal.ofReal_zero]
      · simp only [if_neg fun q => o (v.1 q).2, mul_zero, ite_self, if_neg o]
    refine (lintegral_congr_ae ((ae_good b ε hor d J θ n).mono pt)).trans ?_
    split_ifs
    · exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    · exact lintegral_zero
  rw [muB_lint P g _ (Hw_meas b ε P hor d J y θ)]
  simp only [term]
  have W0 : er (K * gR b ε hor d g θ * W) = er (K * gR b ε hor d g θ) * ENNReal.ofReal W := ENNReal.ofReal_mul (mul_nonneg K0 (gR_nn b ε hor d g hg θ))
  rw [W0, hW, Finset.mul_sum]
  have s1 : ∀ α : KT d, (∑' n : ℕ, ∑ ev : Fin n → EvT d, if okA b d θ.1.2.2 α then er (K * gR b ε hor d g θ) * ∫⁻ t in Simp n J, ENNReal.ofReal (go (Fst b ε hor) (Cst b ε hor P g y) (aL b P.μ y) (Mt b ε hor d θ ev t) 0 (gam b d θ.1.2.2 α) J (gam b d θ.1.2.2 α)) else 0) =
      if okA b d θ.1.2.2 α then er (K * gR b ε hor d g θ) * PM J (fun l : List (ℝ × EvT d) => ENNReal.ofReal (go (Fst b ε hor) (Cst b ε hor P g y) (aL b P.μ y) (mrg (inj Sum.inl l) θ.1.1 θ.2 fun k => .inr (θ.1.2.1 k)) 0 (gam b d θ.1.2.2 α) J (gam b d θ.1.2.2 α))) else 0 := fun α => by
    split_ifs
    · unfold PM; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun n => (Finset.mul_sum _ _ _).symm
    · simp
  simp only [s1, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun α _ => gam b d θ.1.2.2 α) (fun γ _ => lp b γ) (fun α h => ?_) (fun γ h => ?_) (fun α h => ?_) (fun γ h => ?_) fun α h => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, gam_mk b ε hor d hf α⟩
  · have h := (Finset.mem_filter.1 h).2; have k : okA b d θ.1.2.2 (lp b γ) := by { rw [← h]; exact lp_ok b ε hor d γ }
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩
  · exact gam_lp b d hf (Finset.mem_filter.1 h).2
  · have h := (Finset.mem_filter.1 h).2; dsimp only; rw [← h]; exact gam_inv b ε hor d γ
/-- **`B3S` holds**: labels to letters -/
theorem B3S_of (hD : D.Good) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {g : ℝ} (hg : 0 ≤ g) : B3S b ε P hor d J g := by
  classical
  intro y hy hs θ vd hθ
  obtain ⟨W, W0, e1, e2⟩ := WP_paths b ε hor P g y hD hev hd hτ hg hs (Nat.cast_nonneg J) θ hθ
  have key := Hw_int b ε P hor d J y g hD hev hd hτ hg hs vd hθ e2
  rw [e1]
  have uG : (Finset.univ.biUnion fun i : Fin 1 => mkB b ε hor d J ((fun _ : Fin 1 => θ) i, false)) = mkB b ε hor d J (θ, false) := by
    ext z; simp
  have w0 : ∀ ω : Hs d, 0 ≤ wR P d J y ω := fun ω => mul_nonneg (Finset.prod_nonneg fun i _ => taR_nn P d y hs _) (Real.exp_pos _).le
  let F : Hs d → ℝ := fun ω => if V0 b ε hor θ ω then wR P d J y ω else 0
  have mF : Measurable F := Measurable.ite (V0_meas b ε hor d θ) (wR_meas P d J y) measurable_const
  have F0 : ∀ ω, 0 ≤ F ω := fun ω => by show 0 ≤ (if V0 b ε hor θ ω then wR P d J y ω else 0); split_ifs; exacts [w0 ω, le_rfl]
  unfold W20; rw [uG]
  show ∫ ω : HB d J, wT P hor J (FH.W.cx y) ω.1 * ∏ i : Fin 1, (if veto b ε hor d J ω.1 θ then (1:ℂ) else 0) ∂muB P J g (mkB b ε hor d J (θ, false)) = _
  have s1 : ∫ ω : HB d J, wT P hor J (FH.W.cx y) ω.1 * ∏ i : Fin 1, (if veto b ε hor d J ω.1 θ then (1:ℂ) else 0) ∂muB P J g (mkB b ε hor d J (θ, false)) = ∫ ω : HB d J, ((F ω.1 : ℝ) : ℂ) ∂muB P J g (mkB b ε hor d J (θ, false)) := by
    refine integral_congr_ae ((ae_mkd b ε P hor d J g hθ).mono fun ω h => ?_)
    dsimp only
    rw [Fin.prod_univ_one, wT_wR P hor d J y hy, if_congr (veto_iff b ε hor J hθ h) rfl rfl]
    show _ = (((if V0 b ε hor θ ω.1 then wR P d J y ω.1 else 0 : ℝ)) : ℂ)
    split_ifs <;> simp
  rw [s1, integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (f := fun ω : HB d J => F ω.1) (Filter.Eventually.of_forall fun ω => F0 ω.1) (mF.comp measurable_subtype_coe).aestronglyMeasurable]
  have s2 : ∫⁻ ω : HB d J, ENNReal.ofReal (F ω.1) ∂muB P J g (mkB b ε hor d J (θ, false)) = ∫⁻ ω : HB d J, Hw b ε P hor d J y θ ω.1 ∂muB P J g (mkB b ε hor d J (θ, false)) :=
    lintegral_congr fun ω => by show ENNReal.ofReal (if V0 b ε hor θ ω.1 then wR P d J y ω.1 else 0) = (if V0 b ε hor θ ω.1 then er (wR P d J y ω.1) else 0); split_ifs; exacts [rfl, ENNReal.ofReal_zero]
  rw [s2, key]
  show ((ENNReal.toReal (ENNReal.ofReal _) : ℝ) : ℂ) = _
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Real.exp_pos _).le (gR_nn b ε hor d g hg θ)) W0)]
  have e : gP b ε hor d g θ = ((gR b ε hor d g θ : ℝ) : ℂ) := by
    unfold gP gR; rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun k _ => by split_ifs <;> simp
  rw [e]; push_cast; ring
/-- **(A20) before the splitting into connected families** -/
theorem one_conf' (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {g : ℝ} (hg : 0 ≤ g) (y : FHG.Fld) (hy : y.hor = hor) (hs : |y.s| ≤ 1 / 2) :
    ((FH.P.ZexP D ε P.μ P.ν d J y g : ℝ) : ℂ) = ∫ ω in {ω : (𝐘).Ω | Valid true ω}, swF b ε P hor d J (FH.W.cx y) ω * W20 b ε P hor d J g (FH.W.cx y) (fun _ : Fin 1 => ω) ∂(𝐘).ref J :=
  one_conf b ε P hor d J hD hε hev hd hτ (B3S_of b ε P hor d J hD hev hd hτ hg) y hy hs
/-- (A20) from (c) alone -/
theorem A7S3_of' (hD : D.Good) (hε : 0 < ε) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) {g : ℝ} (hg : 0 ≤ g) (hc : C3S b ε P hor d J g) : A7S3 b ε P hor d J g :=
  A7S3_of b ε P hor d J hD hε hev hd hτ (B3S_of b ε P hor d J hD hev hd hτ hg) hc
end
end FH.PD
#print axioms FH.PD.B3S_of
#print axioms FH.PD.one_conf'
#print axioms FH.PD.A7S3_of'
