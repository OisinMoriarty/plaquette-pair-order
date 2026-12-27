/-
W17_Use. For the users of the family of W17_Family: the probe bounds for `noRead` and for point samples of
the density with the constant 8; the windows `Wins.O`, `Wins.V` in a cell are the cut of the family by
half-open bins; the z flow of an ordinary event and of a letter has divergence equal to the change of the charge.
-/
import FH.W17_Family
import FH.W13_Need
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W17
open Classical FH.PC FH.PD FH.C86Q FH.W14 FH.W14.Chan FH.W14.Reduce FH.W13 FH.C86Z

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d : ℕ} [NeZero d]

theorem probes3_none {J : ℕ} [NeZero J] (hD : D.Good) (h₂ : 2 ≤ d) :
    Interface.Probes b ε hor d J (noRead J) (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) 8 :=
  probes_of (fun s x => (ord3 h₂ s x).trans (by norm_num)) (fun _ _ => measurable_const)
    (fun s v => (vert3 hD h₂ s v).trans (by have : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _; linarith)) (fun _ _ => measurable_const)

/-- the density enters through two point samples: constant 8 -/
theorem probes3_sample {J : ℕ} [NeZero J] (hD : D.Good) (h₂ : 2 ≤ d) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) :
    Interface.Probes b ε hor d J (Readout.sample u hu) (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) 8 := by
  have h := FH.W13.Phys.sample_probes (probes3_none (J := J) (b := b) (ε := ε) (hor := hor) hD h₂) u hu
  rwa [show max (8:ℝ) (Fintype.card Bool) = 8 by simp; norm_num] at h

/-- **the windows are the cut of the family**: window m of the channel ch in the cell k -/
theorem wins_O (h₂ : 2 ≤ d) {m : ℕ} (x y : Fin m → ℝ) (k : ℕ) (s : ℝ) (a : Ac d) (e : Fin m × Ev3 d) :
    Wins.O (coupA b ε hor d h₂) h₂ ⟨fun e : Fin m × Ev3 d => x e.1, fun e => y e.1, fun e => e.2.1, fun e => e.2.2, fun e => phase e.2.1⟩ k s a e =
      FH.Q84.Need.cutO d (ro3 b ε hor d h₂) (fun j => Set.Ioc ((k:ℝ) + x j) (k + y j)) s a e := by
  unfold Wins.O FH.Q84.Need.cutO ro3
  simp only [FH.C86Q.win, Set.mem_Ioc]
  split_ifs <;> simp

theorem wins_V (h₂ : 2 ≤ d) {m : ℕ} (x y : Fin m → ℝ) (k : ℕ) (s : ℝ) (v : (Ysy b ε hor d).V) (e : Fin m × Ev3 d) :
    Wins.V (coupA b ε hor d h₂) h₂ ⟨fun e : Fin m × Ev3 d => x e.1, fun e => y e.1, fun e => e.2.1, fun e => e.2.2, fun e => phase e.2.1⟩ k s v e =
      FH.Q84.Need.cutV b ε hor d (ve3 b ε hor d h₂) (fun j => Set.Ioc ((k:ℝ) + x j) (k + y j)) s v e := by
  unfold Wins.V FH.Q84.Need.cutV ve3
  simp only [FH.C86Q.win, Set.mem_Ioc]
  split_ifs <;> simp

/-- **divergence of the z flow at an ordinary event of nonzero rate** = change of the charge.
The rate hypothesis is needed: a pin event changes the charge by 1 or -1 and has no flow; its rate is 0 without pins. -/
theorem div_ord (h₂ : 2 ≤ d) (a : EvT d) (h0 : rt P 0 FHG.Fld.zero a.1 ≠ 0) (x : HI.Site d) :
    ∑ i : Link d, ((if x = i.snd then C86B.move (.inl a : Ac d) i else 0) - (if x = i.fst then C86B.move (.inl a : Ac d) i else 0)) =
      ((R6.dA (.inl a : Ac d) (vP d x) : ℤ) : ℝ) := by
  obtain ⟨a,ha⟩ := a
  have hh := ha
  rw [evo_ix] at hh
  obtain ⟨r,_,hr⟩ := Finset.mem_image.1 hh
  subst a
  rcases r with ⟨i,p,q,p',q'⟩ | ⟨y,p,p'⟩
  · rw [C86B.jump_move h₂ i p q p' q' ha x]
    simp only [C86B.current_move i p q p' q' ha]
    rw [Finset.sum_eq_single i]
    · simp only [if_true]; push_cast; rfl
    · intro j _ hj; simp [hj]
    · exact fun h => absurd (Finset.mem_univ i) h
  · exact absurd ((rt_zero P _).trans (by simp [amplitude, ie])) h0

/-- **divergence of the z flow at a letter which enters the z operator** = change of the doubled charge -/
theorem div_letter (hD : D.Good) (l : Lt (FHG.tor d)) {β α : Sl d → b.Λ} (h : C86F.weight₀ b ε hor l β α ≠ 0) (x : Sl d) :
    C86F.divJ (s := FHG.tor d) (C86F.current b l β α) x = b.q (β x) - b.q (α x) := by
  obtain ⟨h1, h2, h3⟩ := (C86F.weight₀_ne hD).1 h
  exact C86F.current_div hD h1 h3 x

#print axioms probes3_sample
#print axioms wins_O
#print axioms wins_V
#print axioms div_ord
#print axioms div_letter
end FH.W17
