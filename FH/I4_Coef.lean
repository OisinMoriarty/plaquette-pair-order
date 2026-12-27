/-
I4_Coef. The coefficients of one function of the expansion with two occupied slots, for the cut
families of (H22): they depend on the density times only through the time of an occupied density slot
(`ed_read`), so for the event bins the density time may be chosen bin by bin at the cost of ONE
mass F α (`sup_mass`, from LDom). `T4_int`: each term of (H22) as one integral.
-/
import FH.I4_Grid
import FH.K8_Item10

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.I4
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S FH.V84K
open FH.Q84.Need (cutO cutV)
open FH.V84R (Sub nm)

section slots
/-- two occupied slots -/
def tw {Λ : Type} (i j : Fin 4) (p q : Λ) : Slot Λ := update (update vacant i (some p)) j (some q)
theorem tw_ren {Λ Λ' : Type} (φ : Λ → Λ') (i j : Fin 4) (p q : Λ) : Sw.ren 1 φ (tw i j p q) = tw i j (φ p) (φ q) := by
  funext n
  unfold Sw.ren tw
  by_cases h : n = j
  · subst h; simp
  · by_cases h' : n = i
    · subst h'; simp [h]
    · simp [h, h', vacant]
theorem tw_i {Λ : Type} {i j : Fin 4} (h : i ≠ j) (p q : Λ) : tw i j p q i = some p := by simp [tw, h]
theorem tw_j {Λ : Type} (i j : Fin 4) (p q : Λ) : tw i j p q j = some q := by simp [tw]
theorem tw_comm {Λ : Type} {i j : Fin 4} (h : i ≠ j) (p q : Λ) : tw i j p q = tw j i q p := update_comm h _ _ _
end slots

theorem cel_eq {J : ℕ} [NeZero J] {m : ℕ} (k : Fin (m^2)) : FH.K8.dc J (lft J (m^2) k) = cel J m k := by
  refine Fin.ext ?_
  change min ⌊lft J (m^2) k⌋₊ (J-1) = k.val * J / m^2
  have e : ⌊lft J (m^2) k⌋₊ = k.val * J / m^2 := by
    have h := cel_lft (J := J) k
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h.1)).2 h
  rw [e]
  have := (cel J m k).isLt
  change k.val * J / m^2 < J at this
  omega

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

variable (b ε P hor c R₀ N ρ τ) in
/-- the jet of one function for the cut family, read at the times u -/
def cj {T : Type} [Fintype T] (m : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (γ : HB d J)
    (a : (Interface.scalN b ε P hor d J c R₀ N).ι) : Jet (C86Z.Coord T (Pl d) (Fin (m^2) × E)) :=
  (Interface.potN b ε P hor d J c R₀ (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val a γ ∅

/-- change of the readout names -/
theorem cj_ren {T T' : Type} [Fintype T] [Fintype T'] (m : ℕ) (u : T → ℝ) (hu) (u' : T' → ℝ) (hu') (g : T → T') (h : ∀ t, u' (g t) = u t)
    (γ : HB d J) (a) (v : Slot (C86Z.Coord T (Pl d) (Fin (m^2) × E))) :
    cj b ε P hor c R₀ N ρ τ m u' hu' γ a (Sw.ren 1 (nm g id) v) = cj b ε P hor c R₀ N ρ τ m u hu γ a v := by
  have s : Sub (b := b) (ε := ε) (hor := hor) (d := d) (Readout.sample (J := J) u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))
      (Readout.sample u' hu') (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) g id :=
    ⟨fun t F => by change ((F (u' (g t)) : ℝ) : ℂ) = ((F (u t) : ℝ) : ℂ); rw [h], fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  exact Sw.re_pot (π := 1) (P := P) (c := c) (R₀ := R₀) s N a γ ∅ v

variable (b ε P hor c R₀ N ρ τ) in
/-- event in slot i, density in slot j, density time t -/
def ed (m : ℕ) (i j : Fin 4) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ J) (γ : HB d J) (a : (Interface.scalN b ε P hor d J c R₀ N).ι)
    (k : Fin (m^2)) (e : E) (y : HI.Site d) : ℂ :=
  cj b ε P hor c R₀ N ρ τ m (fun _ : Unit => t) (fun _ => ht) γ a (tw i j (.inr (k,e)) (.inl ((), vP d y)))

theorem ed_read {T : Type} [Fintype T] (m : ℕ) (u : T → ℝ) (hu) (i j : Fin 4) (t : T) (γ : HB d J) (a) (k : Fin (m^2)) (e : E) (y : HI.Site d) :
    cj b ε P hor c R₀ N ρ τ m u hu γ a (tw i j (.inr (k,e)) (.inl (t, vP d y))) = ed b ε P hor c R₀ N ρ τ m i j (u t) (hu t) γ a k e y := by
  have h := cj_ren (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) (ρ := ρ) (τ := τ) m (fun _ : Unit => u t) (fun _ => hu t)
    u hu (fun _ => t) (fun _ => rfl) γ a (tw i j (.inr (k,e)) (.inl ((), vP d y)))
  rw [tw_ren] at h
  exact h

section mass
variable {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (h8 : LDom b ε P hor d J c R₀ N 8 F)
  {T' : Type} [Fintype T'] {r₀ : Readout J T'} (hp : Interface.Probes b ε hor d J r₀ ρ τ 8)

theorem cut8 (hp : Interface.Probes b ε hor d J r₀ ρ τ 8) {T : Type} [Fintype T] (hT : (Fintype.card T : ℝ) ≤ 8) (m : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) :
    Interface.Probes b ε hor d J (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8 :=
  RQ.probes_up (max_le le_rfl hT) (FH.W13.Phys.cut_probes hp (bins (J := J) (m^2)).meas (bins (J := J) (m^2)).disj u hu)

include h8 hp in
theorem cj_mass {T : Type} [Fintype T] (hT : (Fintype.card T : ℝ) ≤ 8) (m : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) {γ : HB d J}
    (hγ : γ ∈ Tz d J) (a) : (cj b ε P hor c R₀ N ρ τ m u hu γ a).mass ≤ F a :=
  h8.dom _ _ _ (cut8 hp hT m u hu) a γ hγ ∅

include h8 hp in
/-- **One mass for all event bins, with a density time chosen for each bin.** -/
theorem sup_mass {V : Type} [Fintype V] [Nonempty V] (m : ℕ) (u : V → ℝ) (hu : ∀ v, 0 ≤ u v ∧ u v ≤ J) {i j : Fin 4} (hij : i ≠ j)
    {γ : HB d J} (hγ : γ ∈ Tz d J) (a) (e : E) (y : HI.Site d) (r : Fin (m^2) → V) :
    ∑ k, ‖ed b ε P hor c R₀ N ρ τ m i j (u (r k)) (hu (r k)) γ a k e y‖ ≤ F a := by
  let w : V × Unit → ℝ := fun t => u t.1
  have hw : ∀ t, 0 ≤ w t ∧ w t ≤ J := fun t => hu t.1
  have lp : W13.L.Phys.LProbes b ε hor d J (Readout.sample w hw) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8 :=
    ⟨by norm_num, fun v => cut8 hp (by simp) m (fun t => w (v,t)) fun t => hw (v,t)⟩
  have h := h8.1 (Readout.sample w hw) _ _ lp a γ hγ ∅
  refine le_trans ?_ h
  rcases isEmpty_or_nonempty (Fin (m^2)) with hE | hE
  · rw [Finset.sum_of_isEmpty]
    exact @Jet.nm_nn _ _ (Wt.loc V Unit (Pl d) (Fin (m^2) × E)) _
  let bn : Pat (Fin (m^2) × E) → Fin (m^2) := fun p => match p i with | some (some q) => q.1 | _ => Classical.arbitrary _
  have key := extract (K := Fin (m^2)) (cj b ε P hor c R₀ N ρ τ m w hw γ a) r
    (fun k v => v = tw i j (.inr (k,e)) (.inl ((), vP d y))) bn (by
      rintro k v rfl
      simp only [bn, pats, tw_i hij])
  refine le_trans (Finset.sum_le_sum fun k _ => le_of_eq ?_) key
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  congr 1
  have q := ed_read (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) (ρ := ρ) (τ := τ) m w hw i j (r k, ()) γ a k e y
  refine q.symm.trans ?_
  unfold Jet.pick
  congr 1
  funext n
  unfold putS tw
  by_cases h : n = j
  · subst h; simp [put]
  · by_cases h' : n = i
    · subst h'; simp [h, put]
    · simp [h, h', vacant]
end mass

theorem row_sum {T E : Type} [Fintype T] [Fintype E] (g : HI.Site d → ℝ) (t : T) (F : C86Z.Coord T (Pl d) E → ℂ) :
    ∑ a, V84Z.row g t a * F a = ∑ x, (g x : ℂ) * F (.inl (t,vP d x)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [V84Z.row, zero_mul, Finset.sum_const_zero, add_zero, ite_mul]
  rw [Finset.sum_eq_single t (fun t'' _ h => by simp [h]) (by simp), ← Equiv.sum_comp (vP d)]
  simp

theorem test_sum {E : Type} [Fintype E] {M : ℕ} (k : Fin M) (e : E) (F : C86Z.Coord Bool (Pl d) (Fin M × E) → ℂ) :
    ∑ a, ptest k e a * F a = F (.inr (k,e)) := by
  rw [Fintype.sum_sum_type]
  simp [ptest]

/-- each term of (H22) is one integral -/
theorem T4_int (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) (n : Fin 11)
    (hI : ∀ s s' e e' k l, Integrable (I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n) (Interface.law b ε P hor d J c R₀ N)) :
    Integrable (fun γ => avB fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ) (Interface.law b ε P hor d J c R₀ N) ∧
    T4 b ε P hor (J := J) c R₀ ρ τ N f o a m n =
      ∫ γ, (avB fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ).re ∂Interface.law b ε P hor d J c R₀ N := by
  have i1 (s s' e e' k) := integrable_finset_sum Finset.univ fun l _ => hI s s' e e' k l
  have i2 (s s' e e') := integrable_finset_sum Finset.univ fun k _ => i1 s s' e e' k
  have i3 (s s' e) := integrable_finset_sum Finset.univ fun e' _ => i2 s s' e e'
  have i4 (s s') := integrable_finset_sum Finset.univ fun e _ => i3 s s' e
  have h2 (s s' : Bool) : ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), ∫ γ, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ
      ∂Interface.law b ε P hor d J c R₀ N = ∫ γ, ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ
      ∂Interface.law b ε P hor d J c R₀ N := by
    rw [integral_finset_sum _ fun e _ => i3 s s' e]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_finset_sum _ fun e' _ => i2 s s' e e']
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [integral_finset_sum _ fun k _ => i1 s s' e e' k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum _ fun l _ => hI s s' e e' k l]
  have hi : Integrable (fun γ => avB fun s s' => ∑ e, ∑ e', ∑ k, ∑ l, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ) (Interface.law b ε P hor d J c R₀ N) := by
    unfold avB
    exact (integrable_finset_sum _ fun s _ => integrable_finset_sum _ fun s' _ => i4 s s').div_const 4
  refine ⟨hi, ?_⟩
  rw [reCLM_int hi]
  unfold T4
  simp only [h2]
  rw [FH.K8.avB_int i4]
end FH.I4
#print axioms FH.I4.sup_mass
#print axioms FH.I4.T4_int
