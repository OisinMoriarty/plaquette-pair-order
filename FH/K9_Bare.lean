/-
K9_Bare. The density primitive on the whole time circle, its one-sided limits
at the events along the discrete times `pt`, and the average over the four
signs. `av_lim` is stated for two events and two shifts, so it serves (H19)
(times u3) and (H22) (times u4).
-/
import FH.K9_Cont
import FH.K9_Seam
import FH.V84K_Clauses

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K9
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86Q FH.C86Q.TT FH.V84S
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}

variable (b ε P hor c R₀ N) in
/-- effective density of the row f at the time u of the circle -/
def Vc (f : HI.Site d → ℝ) (u : ℝ) (hu : 0 ≤ u ∧ u ≤ J) (γ : HB d J) : ℂ :=
  V84Z.rd (V84Z.row (E := Empty) f ()) (V84Z.dens d J (Readout.sample (fun _ : Unit => u) fun _ => hu) γ) +
    V84Z.blk (fun _ => V84Z.row (E := Empty) f ()) ((Interface.potN b ε P hor d J c R₀ (Readout.sample (fun _ : Unit => u) fun _ => hu)
      (fun _ _ (e : Empty) => e.elim) (fun _ _ e => e.elim) N).on Finset.univ γ ∅) {1}

/-- the two ends of the circle agree -/
theorem Vc_seam {γ : HB d J} (hc : cls J γ.1) (f : HI.Site d → ℝ) {u u' : ℝ} (hu hu') (h : SameT J u u') :
    Vc b ε P hor c R₀ N f u hu γ = Vc b ε P hor c R₀ N f u' hu' γ := by
  unfold Vc
  rw [dens_seam hc (fun _ => hu) (fun _ => hu') fun _ => h, pot_seam (fun _ => hu) (fun _ => hu') fun _ => h]

/-- in the cell k it is the row of B -/
theorem Vc_cell (hD : D.Good) (h₂ : 2 ≤ d) (k : Fin J) {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (f : HI.Site d → ℝ) {u : ℝ} (hu)
    (h : u = k + s) (γ : HB d J) :
    Vc b ε P hor c R₀ N f u hu γ = ((∑ x, f x * (C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s : ℝ) : ℂ) :=
  B_read hD h₂ k.isLt hs (fun _ => hu) () h f 1 (fun _ => V84Z.row f ()) rfl γ

/-- a time of the circle lies in a closed cell -/
theorem cell_of {u : ℝ} (hu : 0 ≤ u ∧ u ≤ J) : ∃ (k : Fin J) (s : ℝ), (0 ≤ s ∧ s ≤ 1) ∧ u = k + s := by
  have hJ : 0 < J := Nat.pos_of_ne_zero (NeZero.ne J)
  rcases hu.2.lt_or_eq with h | h
  · refine ⟨⟨⌊u⌋₊, (Nat.floor_lt hu.1).2 h⟩, u - ⌊u⌋₊, ⟨?_, ?_⟩, by simp⟩
    · linarith [Nat.floor_le hu.1]
    · linarith [Nat.lt_floor_add_one u]
  · refine ⟨⟨J-1, by omega⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [h]
    have : ((J-1 : ℕ) : ℝ) = J - 1 := by rw [Nat.cast_sub hJ]; simp
    simp only [this]; ring

/-- every density factor of an expansion is `Vc` at its time -/
theorem read_Vc (hD : D.Good) (h₂ : 2 ≤ d) {T E : Type} [Fintype T] [Fintype E] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
    {u : T → ℝ} (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (t : T) (f : HI.Site d → ℝ) (i : Fin 4) (p : Fin 4 → C86Z.Coord T (Pl d) E → ℂ)
    (hp : p i = V84Z.row f t) (γ : HB d J) :
    V84Z.rd (p i) (V84Z.dens d J (Readout.sample u hu) γ) +
      V84Z.blk p ((Interface.potN b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N).on Finset.univ γ ∅) {i} =
      Vc b ε P hor c R₀ N f (u t) (hu t) γ := by
  obtain ⟨k, s, hs, e⟩ := cell_of (hu t)
  rw [Vc_cell hD h₂ k hs f (hu t) e γ]
  exact B_read hD h₂ k.isLt hs hu t e f i p hp γ

/-- the left limits exist at γ -/
def Lefts (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (P : Params) (J : ℕ) [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) (γ : HB d J) : Prop :=
  ∀ (k : Fin J) x t, 0 < t → t ≤ 1 →
    Tendsto (fun s => (path b ε P hor d J c R₀ N q h₂).B x k s γ) (𝓝[<] t) (𝓝 ((path b ε P hor d J c R₀ N q h₂).Bl x k t γ))

theorem raw_nhds {t : ℝ} (h0 : 0 < t) {cc : ℝ} (hc : 0 < cc) (s : Bool) :
    Tendsto (fun m : ℕ => raw J m cc s t) atTop (if s then 𝓝[>] t else 𝓝[<] t) := by
  have a := raw_tendsto (Jpos J) h0 cc s
  have e := raw_side (Jpos J) h0 hc s
  cases s with
  | true => exact tendsto_nhdsWithin_iff.2 ⟨a, by simpa using e⟩
  | false => exact tendsto_nhdsWithin_iff.2 ⟨a, by simpa using e⟩

section lim
variable (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
local notation "𝐐" => path b ε P hor d J c R₀ N q h₂
variable {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
  (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
include hD h hm hloc h9 hν hδ hC

theorem lefts_ae : ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N, Lefts q h₂ P J c R₀ N γ := by
  have l : J86S.LeftVersion 𝐐 := FH.C86Q.TT.left q h₂ hD h hm hloc h9 hν hδ hC
  exact l.mono fun γ hγ k x t h0 h1 => hγ k x t h0 h1

/-- **one-sided limits along the discrete times** at a time strictly inside a cell -/
theorem side_lim {γ : HB d J} (hγ : Goods b ε P hor d J c R₀ N h₂ γ) (hl : Lefts q h₂ P J c R₀ N γ) (f : HI.Site d → ℝ)
    (k : Fin J) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) {cc : ℝ} (hc : 0 < cc) (r : Bool) :
    Tendsto (fun m : ℕ => Vc b ε P hor c R₀ N f (V84S.pt J m cc r (ix J (m^2) (k+s))) (pt_mem (Jpos J) _ _ _ _) γ) atTop
      (𝓝 ((∑ x, f x * (if r then (𝐐).B x k s γ else (𝐐).Bl x k s γ) : ℝ) : ℂ)) := by
  have k0 : (0:ℝ) ≤ (k:ℕ) := Nat.cast_nonneg _
  have kJ : ((k:ℕ):ℝ) + 1 ≤ J := by exact_mod_cast k.isLt
  have t0 : 0 < (k:ℝ) + s := by linarith
  have hin : ∀ᶠ m : ℕ in atTop, raw J m cc r (k+s) ∈ Set.Ioo (k:ℝ) (k+1) :=
    (raw_tendsto (Jpos J) t0 cc r).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have sub : Tendsto (fun m : ℕ => raw J m cc r (k+s) - k) atTop (if r then 𝓝[>] s else 𝓝[<] s) := by
    cases r with
    | true =>
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (raw_tendsto (Jpos J) t0 cc true).sub_const (k:ℝ)
      · filter_upwards [raw_side (Jpos J) t0 hc true] with m hm'
        simp only [if_true] at hm'
        change s < _; linarith
    | false =>
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (raw_tendsto (Jpos J) t0 cc false).sub_const (k:ℝ)
      · filter_upwards [raw_side (Jpos J) t0 hc false] with m hm'
        simp only [Bool.false_eq_true, if_false] at hm'
        change _ < s; linarith
  have lim : Tendsto (fun m : ℕ => ((∑ x, f x * (𝐐).B x k (raw J m cc r (k+s) - k) γ : ℝ) : ℂ)) atTop
      (𝓝 ((∑ x, f x * (if r then (𝐐).B x k s γ else (𝐐).Bl x k s γ) : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp (tendsto_finset_sum _ fun x _ => Tendsto.const_mul _ ?_)
    cases r with
    | true => exact (B_right q h₂ hD h hm hloc h9 hν hδ hC hγ k x h0.le h1).comp sub
    | false => exact (hl k x s h0 h1.le).comp sub
  refine lim.congr' ?_
  filter_upwards [hin, pt_raw (Jpos J) t0 (by linarith) cc r] with m hm1 hm2
  symm
  exact Vc_cell hD h₂ k ⟨by linarith [hm1.1], by linarith [hm1.2]⟩ f _ (by rw [hm2]; ring) γ

/-- **the four signs**: two times, two shifts -/
theorem av_lim {γ : HB d J} (hγ : Goods b ε P hor d J c R₀ N h₂ γ) (hl : Lefts q h₂ P J c R₀ N γ) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    (e e' : Link d) (k k' : Fin J) {s s' : ℝ} (h0 : 0 < s) (h1 : s < 1) (h0' : 0 < s') (h1' : s' < 1) {cc cc' : ℝ} (hc : 0 < cc) (hc' : 0 < cc') :
    Tendsto (fun m : ℕ => avB fun r r' =>
      (Vc b ε P hor c R₀ N (f e) (V84S.pt J m cc r (ix J (m^2) (k+s))) (pt_mem (Jpos J) _ _ _ _) γ - o e) *
      (Vc b ε P hor c R₀ N (f e') (V84S.pt J m cc' r' (ix J (m^2) (k'+s'))) (pt_mem (Jpos J) _ _ _ _) γ - o e')) atTop
      (𝓝 ((HR.Rmid 𝐐 f o e k s γ * HR.Rmid 𝐐 f o e' k' s' γ : ℝ) : ℂ)) := by
  have H (r r' : Bool) := ((side_lim q h₂ hD h hm hloc h9 hν hδ hC hγ hl (f e) k h0 h1 hc r).sub_const (o e : ℂ)).mul
    ((side_lim q h₂ hD h hm hloc h9 hν hδ hC hγ hl (f e') k' h0' h1' hc' r').sub_const (o e' : ℂ))
  have L := (tendsto_finset_sum Finset.univ fun r _ => tendsto_finset_sum Finset.univ fun r' _ => H r r').div_const (4:ℂ)
  have m1 (e : Link d) (k : Fin J) (s : ℝ) : HR.Rmid 𝐐 f o e k s γ =
      ((∑ x, f e x * (𝐐).B x k s γ - o e) + (∑ x, f e x * (𝐐).Bl x k s γ - o e)) / 2 := by
    unfold HR.Rmid
    have : ∀ x, f e x * (((𝐐).B x k s γ + (𝐐).Bl x k s γ)/2) = (f e x * (𝐐).B x k s γ + f e x * (𝐐).Bl x k s γ)/2 := fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_div, Finset.sum_add_distrib]
    ring
  convert L using 2
  rw [m1, m1]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  push_cast
  ring
end lim
end FH.K9
#print axioms FH.K9.read_Vc
#print axioms FH.K9.lefts_ae
#print axioms FH.K9.side_lim
#print axioms FH.K9.av_lim
