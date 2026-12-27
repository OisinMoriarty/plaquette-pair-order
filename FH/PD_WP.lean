/-
FH.PD_WP: **(b) in the true system, on site labels** (`WP_paths`): the ordinary evolution through the ports of a marked configuration equals the integral over free events, with the vertices of the configuration inserted at their times: rates `rt` of the path measure, slope on the successes,
an event applies only if its sites are successes (that is the veto). Real fields, `0 ≤ g`, `|s| ≤ 1/2` (all rates nonnegative). No axioms, no `sorry`.
-/
import FH.PD_Lab
open MeasureTheory Matrix FH.AR FH.HI FH.HR FH.HX FH.PA FH.P FH.HX.Pm
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
section
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}
lemma ch_sc (Vo : ℝ → Matrix (S → Y.Λ) (S → Y.Λ) ℂ) (n : ℕ) (v : Fin (n+1) → Y.V) (u : Fin (n+1) → ℝ) (t : ℝ) (β α : S → Y.Λ) :
    ch Vo (prt (Y := Y)) (n+1) v u t β α = ∑ δ, (∑ γ, Vo (t - u (Fin.last n)) β γ * prt (v (Fin.last n)) γ δ) * ch Vo (prt (Y := Y)) n (Fin.init v) (Fin.init u) (u (Fin.last n)) δ α := by
  show (Vo (t - u (Fin.last n)) * prt (v (Fin.last n)) * ch Vo prt n (Fin.init v) (Fin.init u) (u (Fin.last n))) β α = _
  rw [mul_apply]; exact Finset.sum_congr rfl fun δ _ => by rw [mul_apply]
end
section
variable {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool) {d : ℕ} [NeZero d]
local notation "𝐘" => Ysy b ε hor d
abbrev ItY := EvT d ⊕ (𝐘).V
open Classical in
/-- step of a vertex on labels -/
def stV (v : (𝐘).V) (α : Sl d → b.Λ) : Option (Sl d → b.Λ) := if ∀ x ∈ (𝐘).X v.1, α x = v.2.1 x then some fun x => if x ∈ (𝐘).X v.1 then v.2.2 x else α x else none
def Fst : ItY b ε hor (d := d) → (Sl d → b.Λ) → Option (Sl d → b.Λ) | .inl e => stL b (Sum.inl e) | .inr v => stV b ε hor v
def Cst (P : Params) (g : ℝ) (y : FHG.Fld) : ItY b ε hor (d := d) → ℝ | .inl e => rt P g y e.1 | .inr _ => 1
lemma prt_st (v : (𝐘).V) (γ δ : Sl d → b.Λ) : prt (Y := 𝐘) v γ δ = open Classical in if stV b ε hor v δ = some γ then 1 else 0 := by
  classical
  have key : ((∀ x ∈ (𝐘).X v.1, δ x = v.2.1 x ∧ γ x = v.2.2 x) ∧ ∀ x, x ∉ (𝐘).X v.1 → γ x = δ x) ↔ stV b ε hor v δ = some γ := by
    unfold stV
    constructor
    · rintro ⟨h1, h2⟩
      rw [if_pos fun x hx => (h1 x hx).1]; congr 1; funext x; split_ifs with hx
      · exact (h1 x hx).2.symm
      · exact (h2 x hx).symm
    · intro h; split_ifs at h with c
      have h := Option.some.inj h
      refine ⟨fun x hx => ⟨c x hx, ?_⟩, fun x hx => ?_⟩
      · rw [← h]; exact if_pos hx
      · rw [← h]; exact if_neg hx
  by_cases k : stV b ε hor v δ = some γ
  · rw [if_pos k]; exact if_pos (key.2 k)
  · rw [if_neg k]; exact if_neg fun q => k (key.1 q)
variable (P : Params) (g : ℝ) (y : FHG.Fld)
abbrev VrY : ℝ → (Sl d → b.Λ) → (Sl d → b.Λ) → ℝ := Vr (aL b P.μ y) (evB (fun e : EvT d => stL b (Sum.inl e : Ac d)) (fun e => rt P g y e.1))
lemma Vor_re (hD : D.Good) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) (t : ℝ) (β α : Sl d → b.Λ) : Vor b d P.μ y g t β α = ((VrY b P g y t β α : ℝ) : ℂ) := by
  have R : Rl (Gor b d P.μ y g) := by
    rw [Gor_ev b hD hev hd P hτ y g]
    refine .add (.neg (Rdg fun α => Complex.conj_ofReal _)) fun β α => Complex.conj_ofReal _
  have h := RE (R.smul t) β α
  unfold VrY Vr; rw [← Gor_ev b hD hev hd P hτ y g]
  exact (Complex.conj_eq_iff_re.1 h).symm
lemma ch_chV (hD : D.Good) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) : ∀ (n : ℕ) (v : Fin n → (𝐘).V) (u : Fin n → ℝ) (t : ℝ) (β α : Sl d → b.Λ),
    ch (Vor b d P.μ y g) (prt (Y := 𝐘)) n v u t β α = ((chV (Fst b ε hor) (Cst b ε hor P g y) (VrY b P g y) n u (fun k => .inr (v k)) t β α : ℝ) : ℂ)
  | 0, v, u, t, β, α => Vor_re b P g y hD hev hd hτ t β α
  | n+1, v, u, t, β, α => by
    classical
    refine (ch_sc (Y := 𝐘) (Vor b d P.μ y g) n v u t β α).trans ?_
    show _ = ((∑ δ, _ : ℝ) : ℂ)
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun δ _ => ?_
    rw [ch_chV hD hev hd hτ n, mul_comm, Complex.ofReal_mul]; congr 1
    simp only [prt_st, Vor_re b P g y hD hev hd hτ]
    show _ = ((1 * (stV b ε hor (v (Fin.last n)) δ).elim 0 _ : ℝ) : ℂ)
    rw [one_mul]
    cases h : stV b ε hor (v (Fin.last n)) δ with
    | none => simp
    | some γ => simp
open Classical in
/-- **(b), on labels** -/
theorem WP_paths (hD : D.Good) (hev : Even d) (hd : 4 ≤ d) (hτ : P.τ = D.τ) (hg : 0 ≤ g) (hs : |y.s| ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t) (ω : (𝐘).Ω) (hω : ω.2 ∈ Simp ω.1.1 t) :
    ∃ W : ℝ, 0 ≤ W ∧ WP (Y := 𝐘) (Vor b d P.μ y g) t ω = (W : ℂ) ∧
      ENNReal.ofReal W = ∑ α : Sl d → b.Λ, if mk (Y := 𝐘) α = ω.1.2.2 then
        PM t fun l : List (ℝ × EvT d) => ENNReal.ofReal (go (Fst b ε hor) (Cst b ε hor P g y) (aL b P.μ y) (mrg (inj Sum.inl l) ω.1.1 ω.2 fun k => .inr (ω.1.2.1 k)) 0 α t α) else 0 := by
  have hC : ∀ x, 0 ≤ Cst b ε hor (d := d) P g y x := fun x => by
    cases x with
    | inl e => exact rt_nonneg P hg y hs (evo_mem.mp e.2)
    | inr v => exact zero_le_one
  have pp := fun α => path_ports (Fst b ε hor) (Cst b ε hor P g y) (aL b P.μ y) (Sum.inl : EvT d → ItY b ε hor (d := d)) hC ω.1.1 ω.2 (fun k => .inr (ω.1.2.1 k)) t ht hω α α
  let A : (Sl d → b.Λ) → ℝ := fun α => chV (Fst b ε hor) (Cst b ε hor P g y) (VrY b P g y) ω.1.1 ω.2 (fun k => .inr (ω.1.2.1 k)) t α α
  have hVn : ∀ s, 0 ≤ s → ∀ β α, 0 ≤ VrY b P g y s β α := fun s h β α => by
    obtain ⟨X, hX⟩ := isExp_exists (-(diagonal fun k => (aL b P.μ y k : ℂ)) + evB (fun e : EvT d => stL b (Sum.inl e : Ac d)) (fun e => rt P g y e.1)) s
    have e0 : FH.HX.Pm.E ((s:ℂ) • (-(diagonal fun k => (aL b P.μ y k : ℂ)) + evB (fun e : EvT d => stL b (Sum.inl e : Ac d)) (fun e => rt P g y e.1))) β α = X β α := by rw [isExp_eq hX β α]; rfl
    unfold VrY Vr; rw [e0]
    refine (kernel_nonneg _ _ (fun β γ => ⟨?_, Complex.ofReal_im _⟩) h hX β α).1
    show 0 ≤ (((∑ e : EvT d, _ : ℝ)) : ℂ).re
    rw [Complex.ofReal_re]; exact Finset.sum_nonneg fun e _ => by split_ifs; exacts [hC (.inl e), le_rfl]
  have nn : ∀ α, 0 ≤ A α := fun α => chV_nn _ _ hC hVn _ _ _ t ht hω α α
  refine ⟨∑ α, if mk (Y := 𝐘) α = ω.1.2.2 then A α else 0, Finset.sum_nonneg fun α _ => by split_ifs; exacts [nn α, le_rfl], ?_, ?_⟩
  · unfold WP; rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · exact ch_chV b ε hor P g y hD hev hd hτ _ _ _ _ _ _
    · simp
  · rw [ENNReal.ofReal_sum_of_nonneg fun α _ => by split_ifs; exacts [nn α, le_rfl]]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · exact pp α
    · exact ENNReal.ofReal_zero
end
end FH.PD
#print axioms FH.PD.WP_paths
