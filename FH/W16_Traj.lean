/-
FH.W16_Traj. The state of a run at a time: its failed labels are `stR` of the vertices, its letters are the letters `vl` of the history. No axioms, no `sorry`.
-/
import FH.W16_Lab
import FH.PD_B3
open MeasureTheory Matrix FH.AR FH.HI FH.PA FH.PB FH.PD FH.PE FH.C86Z FH.C86Z.Physical FH.W13
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical
section
variable {d : ℕ} [NeZero d]
/-- letter at one site after a list -/
def rl (x : Pl d) (S : ℝ → Prop) : List (ℝ × Ac d) → Letter → Letter
  | [], a => a
  | (s, e) :: l, a => rl x S l (if S s then (tu e x).elim a Prod.snd else a)
lemma rl_app (x : Pl d) (S) : ∀ (l l' : List (ℝ × Ac d)) (a), rl x S (l ++ l') a = rl x S l' (rl x S l a)
  | [], _, _ => rfl
  | (s, e) :: l, l', a => rl_app x S l l' _
lemma rl_no (x : Pl d) (S) : ∀ (l : List (ℝ × Ac d)) (a), (∀ p ∈ l, ¬ S p.1) → rl x S l a = a
  | [], _, _ => rfl
  | (s, e) :: l, a, h => by
    rw [rl, if_neg (h _ (List.mem_cons_self ..))]; exact rl_no x S l a fun p hp => h p (List.mem_cons_of_mem _ hp)
end
section
variable {d : ℕ} [NeZero d]
lemma Wa_rl (x : Pl d) (S) (α : KT d) : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ac d), Wa n ts ev α S x = rl x S (List.ofFn fun i => (ts i, ev i)) (α x)
  | 0, ts, ev => Wa_zero ts ev α S x
  | n+1, ts, ev => by
    rw [Wa_succ, List.ofFn_succ', List.concat_eq_append, rl_app, ← Wa_rl x S α n]
    show _ = if S (ts (Fin.last n)) then _ else _
    cases h : tu (ev (Fin.last n)) x <;> by_cases k : S (ts (Fin.last n)) <;> simp_all <;> rfl
lemma vl_rl (α : KT d) (l : List (ℝ × Ac d)) (x : Pl d) (t : ℝ) : vl (mkH α l) x t = rl x (· ≤ t) l (α x) := by
  have h := vl_Wa l.length (fun i => (l.get i).1) (fun i => (l.get i).2) α x t
  rw [Wa_rl] at h
  refine Eq.trans h ?_
  congr 1; exact List.ofFn_get l
end
section model
variable {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d]
local notation "𝐘" => Ysy b ε hor d
lemma rl_map (v : (𝐘).V) (s : ℝ) (S) (z : Pl d) : ∀ (xs : List (Pl d)) (a : Letter),
    rl z S (xs.map fun x => (s, mkA b ε hor v x)) a = if z ∈ xs ∧ S s then b.prox (v.2.2 z) else a
  | [], a => by simp [rl]
  | x :: xs, a => by
    rw [List.map_cons, rl, rl_map v s S z xs, tu_mkA]
    by_cases k : S s <;> by_cases e : x = z <;> by_cases m : z ∈ xs <;> simp_all [eq_comm]
lemma rl_mb (v : (𝐘).V) (s : ℝ) (S) (z : Pl d) (a : Letter) : rl z S (mb b ε hor v s) a = if (z : Sl d) ∈ (𝐘).X v.1 ∧ S s then b.prox (v.2.2 z) else a := by
  unfold mb; rw [rl_map]
  refine if_congr (and_congr_left' ?_) rfl rfl
  rw [(List.mergeSort_perm _ _).mem_iff]; exact Finset.mem_toList
lemma exL_tm {t : ℝ} {L : List (ℝ × Itm b ε hor d)} (h : ∀ p ∈ L, t < p.1) : ∀ a ∈ exL b ε hor L, ¬ a.1 ≤ t := fun a ha => by
  rw [exL_eq, List.mem_flatMap] at ha
  obtain ⟨p, hp, q⟩ := ha
  rw [ex1_t b ε hor q]; exact not_le.2 (h p hp)
/-- **the state at time t** -/
theorem tra_eq (t : ℝ) : ∀ (L : List (ℝ × Itm b ε hor d)) (α : Sl d → b.Λ), (L.Pairwise fun p q => p.1 < q.1) → okL (Fst b ε hor) L α →
    mk (Y := 𝐘) (tra (Fst b ε hor) L α t) = stR (Y := 𝐘) (vs b ε hor d L) (mk (Y := 𝐘) α) t ∧
      ∀ x : Pl d, b.prox (tra (Fst b ε hor) L α t x) = rl x (· ≤ t) (exL b ε hor L) (b.prox (α x))
  | [], α, _, _ => ⟨rfl, fun _ => rfl⟩
  | (s, z) :: L, α, hp, ⟨γ, h, k⟩ => by
    have hp' := List.pairwise_cons.1 hp
    by_cases st : s ≤ t
    · have i := tra_eq t L γ hp'.2 k
      have e : tra (Fst b ε hor) ((s, z) :: L) α t = tra (Fst b ε hor) L γ t := by rw [tra, if_pos st, h]; rfl
      rw [e, i.1]
      cases z with
      | inl z =>
        refine ⟨by rw [vs_l, mk_free b ε hor d h], fun x => ?_⟩
        rw [i.2 x]; show _ = rl x _ (exL b ε hor L) (if s ≤ t then (tu (Sum.inl z : Ac d) x).elim (b.prox (α x)) Prod.snd else _)
        rw [if_pos st]; congr 1
        have h : stL b (Sum.inl z : Ac d) α = some γ := h
        unfold stL at h
        by_cases c : ∀ (x : Pl d) p, tu (Sum.inl z : Ac d) x = some p → b.succ (α x) = true ∧ b.prox (α x) = p.1
        · rw [if_pos c] at h; rw [← Option.some.inj h]
          show b.prox ((tu (Sum.inl z : Ac d) x).elim (α x) fun p => b.lab p.2) = _
          cases tu (Sum.inl z : Ac d) x with
          | none => rfl
          | some p => exact prox_lab b _
        · rw [if_neg c] at h; cases h
      | inr v =>
        have m := mk_vert b ε hor d h
        refine ⟨by rw [vs_r, m.2]; exact (if_pos st).symm, fun x => ?_⟩
        rw [i.2 x]; show _ = rl x _ (mb b ε hor v s ++ exL b ε hor L) _
        rw [rl_app, rl_mb]; congr 1
        have h : stV b ε hor v α = some γ := h
        unfold stV at h; rw [if_pos m.1] at h; rw [← Option.some.inj h]
        by_cases hx : (x : Sl d) ∈ (𝐘).X v.1
        · rw [if_pos ⟨hx, st⟩]; exact congrArg b.prox (if_pos hx)
        · rw [if_neg fun q => hx q.1]; exact congrArg b.prox (if_neg hx)
    · have lt : ∀ p ∈ (s, z) :: L, t < p.1 := fun p hq => (List.mem_cons.1 hq).elim (fun e => e ▸ not_le.1 st) fun q => (not_le.1 st).trans (hp'.1 p q)
      have e : tra (Fst b ε hor) ((s, z) :: L) α t = α := by rw [tra, if_neg st]
      rw [e]
      refine ⟨(stR_lt fun a ha => ?_).symm, fun x => (rl_no x _ _ _ (exL_tm b ε hor d lt)).symm⟩
      obtain ⟨p, hq, o⟩ := List.mem_filterMap.1 ha
      cases hz : p.2 with
      | inl _ => rw [hz] at o; cases o
      | inr v => rw [hz] at o; rw [← Option.some.inj o]; exact lt p hq
/-- **density of the state**: letters of the history and failed labels of the configuration -/
theorem nu_tra (hD : D.Good) {L : List (ℝ × Itm b ε hor d)} {α : Sl d → b.Λ} (hp : L.Pairwise fun p q => p.1 < q.1) (o : okL (Fst b ε hor) L α)
    {θ : (𝐘).Ω} (hθ : StrictMono θ.2) (h1 : cf θ = vs b ε hor d L) (h2 : θ.1.2.2 = mk (Y := 𝐘) α) (x : Pl d) (t : ℝ) :
    nuW b d x (tra (Fst b ε hor) L α t) = ((vl (mkH (lp b α) (exL b ε hor L)) x t).n : ℝ) + C86B.failedQ b ε hor θ x t := by
  have i := tra_eq b ε hor d t L α hp o
  show b.q (tra (Fst b ε hor) L α t x) = _
  rw [C86B.split_q b ε hor (d := d) hD, i.2 x, vl_rl]
  congr 1; unfold C86B.failedQ; rw [stt_R hθ, h1, h2, ← i.1]
end model
end FH.W16
#print axioms FH.W16.nu_tra
