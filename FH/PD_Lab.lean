/-
FH.PD_Lab: **the ordinary generator on the site labels is the matrix of the free events** (`Gor_ev`): `τ·(Og) + slope on successes = -diag a + evB (stL) (rt)`, `stL` = step of an event on labels (it applies only if the touched sites are successes with the right letters). So the ordinary propagators between ports
have the rates of the path measure (`rt` = amplitude × tilt × `1 + s·skw`); `Lemma A.5(2)` with failed sites as spectators. No axioms, no `sorry`.
-/
import FH.PD_Evt
import FH.PD_Go
import FH.P_Sym
open MeasureTheory Matrix FH.AR FH.HI FH.HR FH.HX FH.PA FH.P FH.HX.Pm
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
section
variable {D : Local} (b : SBas D) {d : ℕ} [NeZero d]
lemma prox_lab (l : Letter) : b.prox (b.lab l) = l := by
  have h : ∃ c, b.lab c = b.lab l := ⟨_, rfl⟩
  unfold SBas.prox; rw [dif_pos h]; exact b.lab_inj h.choose_spec
lemma succ_lab (l : Letter) : b.succ (b.lab l) = true := decide_eq_true ⟨_, rfl⟩
lemma lab_prox {i : b.Λ} (h : b.succ i = true) : b.lab (b.prox i) = i := by
  obtain ⟨a, rfl⟩ := of_decide_eq_true h; rw [prox_lab]
/-- letters of a labelling -/
def lp (α : Sl d → b.Λ) : KT d := fun x => b.prox (α x)
/-- touched sites -/
def tch (e : Ac d) (x : Pl d) : Prop := (tu e x).isSome = true
open Classical in
/-- step of a free event on labels -/
def stL (e : Ac d) (α : Sl d → b.Λ) : Option (Sl d → b.Λ) :=
  if ∀ (x : Pl d) p, tu e x = some p → b.succ (α x) = true ∧ b.prox (α x) = p.1 then some fun x => (tu e (x : Pl d)).elim (α x) fun p => b.lab p.2 else none
lemma stL_iff (h2 : 2 ≤ d) (e : EvT d) (α β : Sl d → b.Λ) : stL b (Sum.inl e : Ac d) α = some β ↔
    (∀ x : Pl d, tch (Sum.inl e : Ac d) x → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ (∀ x : Pl d, ¬ tch (Sum.inl e : Ac d) x → β x = α x) ∧ fT e.1 (lp b α) = some (lp b β) := by
  classical
  rw [fT_tu h2]; unfold stL
  constructor
  · intro h; split_ifs at h with c
    have h := Option.some.inj h
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hx
      refine ⟨(c x p hp).1, ?_⟩; rw [← h]; dsimp only; rw [hp]; exact succ_lab b _
    · rw [← h]; dsimp only; rw [Option.not_isSome_iff_eq_none.1 hx]; rfl
    · rw [if_pos (show ∀ (x : Pl d) p, tu (Sum.inl e) x = some p → lp b α x = p.1 from fun x p hp => (c x p hp).2)]; congr 1; funext x; rw [← h]; unfold lp; dsimp only
      cases tu (Sum.inl e : Ac d) x with
      | none => rfl
      | some p => exact (prox_lab b _).symm
  · rintro ⟨h1, h2, h3⟩
    split_ifs at h3 with c
    have h3 := Option.some.inj h3
    rw [if_pos fun x p hp => ⟨(h1 x (by unfold tch; rw [hp]; rfl)).1, c x p hp⟩]; congr 1; funext x
    cases hx : tu (Sum.inl e : Ac d) x with
    | none => exact (h2 x (by unfold tch; rw [hx]; simp)).symm
    | some p =>
      have := congrFun h3 x; rw [hx] at this
      have s := (h1 x (by unfold tch; rw [hx]; rfl)).2
      show b.lab p.2 = β x
      rw [← lab_prox b s]; exact congrArg b.lab this
lemma tch_mv (h2 : 2 ≤ d) (e : Link d) (q : Letter × Letter × Letter × Letter) (h : ie (.inl (e, q) : PA.Ix d) ∈ evo d) (x : Pl d) : tch (Sum.inl ⟨_, h⟩ : Ac d) x ↔ x = vP d e.fst ∨ x = vP d e.snd := by
  have a1 : PA.tp d (PA.pt (vP d e.fst)) = vP d e.fst := tp_pt _
  have a2 : PA.tp d (nbr (PA.pt (vP d e.fst)) (!e.2)) = vP d e.snd := pt_inj (by rw [pt_tp]; exact redT_nbr h2 e)
  unfold tch tu uo; rw [Option.isSome_map, List.find?_isSome]
  show (∃ u ∈ [(PA.tp d (PA.pt (vP d e.fst)), _), (PA.tp d (nbr (PA.pt (vP d e.fst)) (!e.2)), _)], _) ↔ _
  rw [a1, a2]; simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · rintro ⟨u, rfl | rfl, rfl⟩; exacts [.inl rfl, .inr rfl]
  · rintro (rfl | rfl); exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩]
lemma tch_pn (z : HI.Site d) (q : Letter × Letter) (h : ie (.inr (z, q) : PA.Ix d) ∈ evo d) (x : Pl d) : tch (Sum.inl ⟨_, h⟩ : Ac d) x ↔ x = vP d z := by
  have a1 : PA.tp d (PA.pt (vP d z)) = vP d z := tp_pt _
  unfold tch tu uo; rw [Option.isSome_map, List.find?_isSome]
  show (∃ u ∈ [(PA.tp d (PA.pt (vP d z)), _)], _) ↔ _
  rw [a1]; simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  exact ⟨fun ⟨u, h, k⟩ => by rw [← k, h], fun h => ⟨_, rfl, h.symm⟩⟩
open Classical in
/-- entries of the label step, by the index of the event -/
def rtL (P : Params) (y : FHG.Fld) (g : ℝ) (β α : Sl d → b.Λ) : FreeEvent → ℝ := fun e => if h : e ∈ evo d then (if stL b (Sum.inl ⟨e, h⟩ : Ac d) α = some β then rt P g y e else 0) else 0
open Classical in
lemma ev_sum (h2 : 2 ≤ d) (P : Params) (y : FHG.Fld) (g : ℝ) (β α : Sl d → b.Λ) :
    (∑ e : EvT d, if stL b (Sum.inl e : Ac d) α = some β then rt P g y e.1 else 0) =
      (∑ e : Link d, if ((∀ x : Pl d, x = vP d e.fst ∨ x = vP d e.snd → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ (x = vP d e.fst ∨ x = vP d e.snd) → β x = α x) then
        P.τ * mvW (!e.2) (tlt d y e) (ske d y e) (b.prox (α (vP d e.fst))) (b.prox (α (vP d e.snd))) (b.prox (β (vP d e.fst))) (b.prox (β (vP d e.snd))) else 0) +
      ∑ z : HI.Site d, if ((∀ x : Pl d, x = vP d z → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ x = vP d z → β x = α x) ∧ pinMove (b.prox (α (vP d z))) (b.prox (β (vP d z))) = true then Real.sqrt 2 * g * P.τ else 0 := by
  have e0 : (∑ e : EvT d, if stL b (Sum.inl e : Ac d) α = some β then rt P g y e.1 else 0) = ∑ e : EvT d, rtL b P y g β α e.1 := Finset.sum_congr rfl fun e _ => by unfold rtL; rw [dif_pos e.2]
  rw [e0, sum_evo, sum_ix]
  set r := (kE (L := d)).symm (lp b β) with hr
  set t := (kE (L := d)).symm (lp b α) with ht
  have kr : kE r = lp b β := kE.apply_symm_apply _
  have kt : kE t = lp b α := kE.apply_symm_apply _
  have lr : ∀ z, lt (r z) = b.prox (β (vP d z)) := fun z => by rw [← kE_at, kr]; rfl
  have lt' : ∀ z, lt (t z) = b.prox (α (vP d z)) := fun z => by rw [← kE_at, kt]; rfl
  have eq0 : ∀ z, β (vP d z) = α (vP d z) → r z = t z := fun z h => ltE.injective (show lt (r z) = lt (t z) by rw [lr, lt', h])
  have mem : ∀ i : PA.Ix d, oi i → ie i ∈ evo d := fun i hi => by rw [evo_ix]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    have M := move_sum h2 P g y e r t
    rw [kr, kt, lr, lr, lt', lt'] at M
    split_ifs with W
    · have o : off2 e.snd e.fst r t := fun z z1 z2 => eq0 z (W.2 _ fun k => k.elim (fun k => z2 ((vP d).injective k)) fun k => z1 ((vP d).injective k))
      rw [if_pos o] at M; rw [← M]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with o1 o2 o2
      · unfold rtL; rw [dif_pos (mem _ o1), if_pos]
        refine (stL_iff b h2 _ α β).2 ⟨fun x hx => W.1 x ((tch_mv h2 e q _ x).1 hx), fun x hx => W.2 x fun k => hx ((tch_mv h2 e q _ x).2 k), o2⟩
      · unfold rtL; rw [dif_pos (mem _ o1), if_neg]
        exact fun k => o2 ((stL_iff b h2 _ α β).1 k).2.2
      · rfl
    · refine Finset.sum_eq_zero fun q _ => ?_
      split_ifs with o1
      · unfold rtL; rw [dif_pos (mem _ o1), if_neg]
        intro k; obtain ⟨k1, k2, -⟩ := (stL_iff b h2 _ α β).1 k
        exact W ⟨fun x hx => k1 x ((tch_mv h2 e q _ x).2 hx), fun x hx => k2 x fun k => hx ((tch_mv h2 e q _ x).1 k)⟩
      · rfl
  · refine Finset.sum_congr rfl fun z _ => ?_
    have M := pin_sum P g y z r t
    rw [kr, kt, lr, lt'] at M
    by_cases W : (∀ x : Pl d, x = vP d z → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ x = vP d z → β x = α x
    · have o : ∀ w, w ≠ z → r w = t w := fun w hw => eq0 w (W.2 _ fun k => hw ((vP d).injective k))
      have c : ((∀ w, w ≠ z → r w = t w) ∧ pinMove (b.prox (α (vP d z))) (b.prox (β (vP d z))) = true) ↔ (((∀ x : Pl d, x = vP d z → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ x = vP d z → β x = α x) ∧ pinMove (b.prox (α (vP d z))) (b.prox (β (vP d z))) = true) :=
        ⟨fun h => ⟨W, h.2⟩, fun h => ⟨o, h.2⟩⟩
      rw [if_congr c rfl rfl] at M; rw [← M]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with o1 o2 o2
      · unfold rtL; rw [dif_pos (mem _ o1), if_pos]
        refine (stL_iff b h2 _ α β).2 ⟨fun x hx => W.1 x ((tch_pn z q _ x).1 hx), fun x hx => W.2 x fun k => hx ((tch_pn z q _ x).2 k), o2⟩
      · unfold rtL; rw [dif_pos (mem _ o1), if_neg]
        exact fun k => o2 ((stL_iff b h2 _ α β).1 k).2.2
      · rfl
    · rw [if_neg fun k => W k.1]; refine Finset.sum_eq_zero fun q _ => ?_
      split_ifs with o1
      · unfold rtL; rw [dif_pos (mem _ o1), if_neg]
        intro k; obtain ⟨k1, k2, -⟩ := (stL_iff b h2 _ α β).1 k
        exact W ⟨fun x hx => k1 x ((tch_pn z q _ x).2 hx), fun x hx => k2 x fun k => hx ((tch_pn z q _ x).1 k)⟩
      · rfl
/-- rate of a labelling: minus the slope on the successes -/
def aL (μ : ℝ) (y : FHG.Fld) (α : Sl d → b.Λ) : ℝ := -∑ x, if b.succ (α x) then (D.τ * μ + y.v) * b.q (α x) else 0
/-- **the ordinary generator is the matrix of the free events on labels** -/
theorem Gor_ev (hD : D.Good) (hev : Even d) (hd : 4 ≤ d) (P : Params) (hτ : P.τ = D.τ) (y : FHG.Fld) (g : ℝ) :
    Gor b d P.μ y g = -(diagonal fun α => (aL b P.μ y α : ℂ)) + evB (fun e : EvT d => stL b (Sum.inl e : Ac d)) (fun e => rt P g y e.1) := by
  classical
  have ok : (FHG.tor d).Ok := by unfold FHG.Shape.Ok; rw [if_pos (show (FHG.tor d).per = true from rfl)]; exact ⟨hev, hev, hd, hd⟩
  have h2 : 2 ≤ d := by omega
  ext β α
  unfold Gor; rw [Matrix.add_apply, Matrix.add_apply]
  congr 1
  · rw [Matrix.neg_apply]; by_cases h : β = α
    · subst h; rw [diagonal_apply_eq, diagonal_apply_eq]; unfold aL; rw [← Complex.ofReal_neg, neg_neg]; rfl
    · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h, neg_zero]
  · show (D.τ : ℂ) * Og b (FHG.tor d) y g β α = ((∑ e : EvT d, if stL b (Sum.inl e : Ac d) α = some β then rt P g y e.1 else 0 : ℝ) : ℂ)
    rw [ev_sum b h2, FH.PC.Og_entry b _ hD (gr_ok ok).ne, mul_add, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum]
    congr 1
    · rw [← (lkB d h2).sum_comp]; refine Finset.sum_congr rfl fun e _ => ?_
      have m : ∀ x : (FHG.tor d).V, x ∈ PA.Xe (FHG.tor d) (lkB d h2 e) ↔ x = vP d e.fst ∨ x = vP d e.snd := fun x => by
        unfold PA.Xe; rw [Finset.mem_insert, Finset.mem_singleton, lkB_fs, lkB_sn]; exact Iff.rfl
      have c : (((∀ x ∈ PA.Xe (FHG.tor d) (lkB d h2 e), b.succ (β x) = true) ∧ ∀ x ∈ PA.Xe (FHG.tor d) (lkB d h2 e), b.succ (α x) = true) ∧ ∀ z, z ∉ PA.Xe (FHG.tor d) (lkB d h2 e) → β z = α z) ↔
          ((∀ x : Pl d, x = vP d e.fst ∨ x = vP d e.snd → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ (x = vP d e.fst ∨ x = vP d e.snd) → β x = α x) :=
        ⟨fun h => ⟨fun x hx => ⟨h.1.2 x ((m x).2 hx), h.1.1 x ((m x).2 hx)⟩, fun x hx => h.2 x fun k => hx ((m x).1 k)⟩,
          fun h => ⟨⟨fun x hx => (h.1 x ((m x).1 hx)).2, fun x hx => (h.1 x ((m x).1 hx)).1⟩, fun x hx => h.2 x fun k => hx ((m x).2 k)⟩⟩
      rw [if_congr c rfl rfl]; split_ifs
      · rw [← Complex.ofReal_mul, hτ, lkB_fs, lkB_sn]
        have t1 : tiltB (FHG.tor d) y (lkB d h2 e) = tlt d y e := by unfold tiltB tlt; rfl
        have t2 : FH.PC.skB (FHG.tor d) y (lkB d h2 e) = ske d y e := rfl
        rw [t1, t2]; rfl
      · simp
    · refine (Equiv.sum_comp (vP d) (fun x : (FHG.tor d).V => _)).symm.trans (Finset.sum_congr rfl fun z _ => ?_)
      have c : ((b.succ (β (vP d z)) = true ∧ b.succ (α (vP d z)) = true) ∧ (∀ w : (FHG.tor d).V, w ≠ vP d z → β w = α w) ∧ pinMove (b.prox (α (vP d z))) (b.prox (β (vP d z))) = true) ↔
          (((∀ x : Pl d, x = vP d z → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ x = vP d z → β x = α x) ∧ pinMove (b.prox (α (vP d z))) (b.prox (β (vP d z))) = true) :=
        ⟨fun h => ⟨⟨fun x hx => by subst hx; exact ⟨h.1.2, h.1.1⟩, h.2.1⟩, h.2.2⟩, fun h => ⟨⟨(h.1.1 _ rfl).2, (h.1.1 _ rfl).1⟩, h.1.2, h.2⟩⟩
      rw [if_congr c rfl rfl]; split_ifs
      · rw [← Complex.ofReal_mul, hτ]; congr 1; ring
      · simp
end
end FH.PD
#print axioms FH.PD.ev_sum
#print axioms FH.PD.Gor_ev
