/-
  The first split removes the opposite face of a singleton raw set.
  Every child that retains at least one raw face has a complete clock.
-/
import FH.SH_RWall
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
    {J : ℕ} {f : E12 → ℤ} {N : LE → ℕ → ℕ × ℕ → ℤ}
    {Z : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} {w : E12 → ℝ}
    {b : E12 → ZMod 2} {s : (mkD J N b).K → ℝ} {Y : ℝ}
    {m : ℕ} {eq : Fin m ≃ (mkD J N b).K}

theorem active (hi : (A.junior I v).Nonempty) {g : Face} (hg : tch v g) :
    relevant I g := by
  by_cases hr : g ∈ I
  · exact Or.inl hr
  refine Or.inr ⟨hr,fun e => ?_⟩
  obtain ⟨f,hf⟩ := hi
  obtain ⟨hf1,hf2⟩ := A.mem_junior.1 hf
  rw [e,Finset.mem_singleton] at hf1
  exact A.opp_dark hg (hf1 ▸ hf2)

theorem Clock.mono {g g' : Face → Prop} (H : Clock P q lam W r I g)
    (hg : ∀ f, g' f → g f) : Clock P q lam W r I g' :=
  ⟨H.paid,fun a ha h => H.plane a ha (hg _ h),H.pair.imp fun h h1 h2 => h (hg _ h1) (hg _ h2)⟩

theorem child_clock (S : St Pal P W r J f N Z w Y b s (lK W s eq))
    (H : Clock P q lam W r I (relevant I)) (hq : 0 < q) (hδ : q ≤ δ) (hgap : δ ≤ Pal.gap)
    (h2 : ∀ κ, ∀ a ∈ r.acts, δ ≤ |s κ - a.t|)
    (h3 : ∀ κ κ', κ ≠ κ' → δ ≤ |s κ - s κ'|) (hi : (A.junior I v).Nonempty) :
    Clock P q lam (ch W v) (rq Pal W r J Z b (lK W s eq) v) (A.junior I v) (fun _ => True) := by
  classical
  have hb := S.big
  have lh : lastLevel P.B W.s = J + 1 := by rw [last_half S.hB S.s2, S.hJ]
  have lc : lastLevel P.B (ch W v).s = J := by rw [ch_s]; exact S.hJ.symm
  have inhF : ∀ {a}, a ∈ inh W r v → tch v a.f := fun ha => SH.inh_face hb S.rok v ha
  have nw : ∀ {a}, a ∈ hv (ch W v) (lK W s eq) → ∃ κ : (mkD J N b).K, ∃ j : Fin 2,
      v = cv κ.1.1 j ∧ a = aK _ W s j κ := fun {a} ha => new_face hb S.wid S.tim S.isL ha
  have cpl : ∀ k ≤ 2 ^ J, ∃ k' ≤ 2 ^ (J + 1), tplane (ch W v) J k = tplane W (J + 1) k' :=
    fun k hk => ⟨_, by
      have := Nat.mul_le_mul_left (2 ^ J) (fin2_le v.2.2)
      rw [pow_succ]; omega, ch_pt v J k⟩
  have act : (rq Pal W r J Z b (lK W s eq) v).acts = inh W r v ++ hv (ch W v) (lK W s eq) := rc_acts v
  have keep {a} (ha : a ∈ inh W r v) (h : old I a) : old (A.junior I v) a :=
    ⟨A.mem_junior.2 ⟨h.1,inhF ha⟩,h.2⟩
  constructor
  · intro a ha h
    rw [act] at ha
    rcases List.mem_append.1 ha with ha|ha
    · exact H.paid _ (mem_inh.1 ha).1 ⟨A.junior_sub _ _ h.1,h.2⟩
    obtain ⟨κ,j,he,rfl⟩ := nw ha
    have t := (A.mem_junior.1 h.1).2
    rw [he] at t
    exact (Fc_not _ _ t).elim
  · intro a ha _ k hk
    rw [lc] at hk ⊢
    obtain ⟨k',a1,a2⟩ := cpl k hk
    rw [a2]
    rw [act] at ha
    rcases List.mem_append.1 ha with ha|ha
    · rw [← lh]
      exact H.plane _ (mem_inh.1 ha).1 (active hi (inhF ha)) k' (by rw [lh]; exact a1)
    obtain ⟨κ,j,-,rfl⟩ := nw ha
    exact (hδ.trans hgap).trans (gap_plane S.tim κ k')
  · rw [act,List.pairwise_append]
    refine ⟨((H.pair.sublist (List.filter_sublist (p := fun a => decide (inB (ch W v) a)))).imp_of_mem
      fun {a a'} ha ha' h _ _ => ?_),new_pair hb S.wid S.tim eq v
        (fun κ κ' hne _ _ _ _ _ _ => ?_),fun a ha a' ha' _ _ => ?_⟩
    · obtain ⟨hne,hh⟩ := h (active hi (inhF ha)) (active hi (inhF ha'))
      exact ⟨hne,hh.imp_left fun ho => ⟨keep ha ho.1,keep ha' ho.2⟩⟩
    · have h := hδ.trans (h3 κ κ' hne)
      exact ⟨FH.X.ne_of_sep hq h,Or.inr h⟩
    obtain ⟨κ,j,-,rfl⟩ := nw ha'
    have h := hδ.trans (h2 κ a (mem_inh.1 ha).1)
    rw [abs_sub_comm] at h
    exact ⟨FH.X.ne_of_sep hq h,Or.inr h⟩

#print axioms child_clock
end FH.QG.SH.R
