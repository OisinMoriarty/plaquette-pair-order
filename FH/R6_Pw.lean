/-
FH.R6_Pw: the pointwise identity behind (C1): for a history with interior free events `s`, exterior free events `t`, marks `Gi` inside and `Go` outside, the sum over the words at `t_-` and `t_+` of (exterior density) × (interior density) with all constraints
is the density of `μ_G` with its constraints (`pw`). No axioms, no `sorry`.
-/
import FH.R6_KerM
import FH.R6_Shuf
import FH.PD_B3
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
open FH.PD (skt_unique skt_pw)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-! ## geometry of the marks -/
lemma dep_cls {Q : Box} {c : RC d J} (h : 0 < dep Q c) : c ∈ cls' (d := d) (J := J) Q := by
  unfold dep at h; dsimp only at h
  obtain ⟨a, b⟩ := lt_min_iff.1 (sub_pos.1 h)
  obtain ⟨b, e⟩ := lt_min_iff.1 b
  unfold cls'; dsimp only
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith only [a], by linarith only [b], by linarith only [e]⟩
lemma mark_out {Q : Box} {z : MkB d J} {a} (h : z.act = some a) (hd : z.cell ∉ cls' (d := d) (J := J) Q) : ¬ inA Q J a := by
  cases z with
  | un x u a₁ a₂ s =>
    obtain rfl : (u.1, (.inr ([(x, a₁, a₂)], some s, decide (s ≠ 0)) : Ac d)) = a := Option.some.inj h
    intro q
    have q2 : inS Q x := q.2 (x, a₁, a₂) (by simp [uo])
    have q1 : inT Q J u.1 := q.1
    have := FH.R5.cell_in (d := d) (J := J) u.2.1 u.2.2 q2 q1
    exact hd this
  | ps x j => cases h
  | ed c nm hd => cases h
lemma mem_unB {G : Finset (MkB d J)} {a} : a ∈ unB G ↔ ∃ z ∈ G, z.act = some a := by unfold unB; rw [List.mem_filterMap]; simp only [Finset.mem_toList]
open Classical in
lemma unB_union {G G' : Finset (MkB d J)} (h : Disjoint G G') : (unB (G ∪ G')).Perm (unB G ++ unB G') := by
  unfold unB; rw [← List.filterMap_append]
  refine List.Perm.filterMap _ ?_
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Finset.coe_toList, Finset.coe_toList, Finset.coe_toList, ← Finset.disjUnion_eq_union _ _ h]; rfl
/-! ## data -/
abbrev KT (d : ℕ) [NeZero d] := Pl d → Letter
/-- free events as actions -/
def lf {n : ℕ} (ev : Fin n → EvT d) (t : Fin n → ℝ) : List (ℝ × Ac d) := List.ofFn fun i => (t i, (Sum.inl (ev i) : Ac d))
lemma mem_lf {n : ℕ} {ev : Fin n → EvT d} {t : Fin n → ℝ} {a} : a ∈ lf ev t ↔ ∃ i, (t i, (Sum.inl (ev i) : Ac d)) = a := by unfold lf; rw [List.mem_ofFn]
/-- the exterior record of a configuration -/
def Er (Go : Finset (MkB d J)) (w : KT d × KT d) (β : KT d) {n : ℕ} (ev : Fin n → EvT d) (t : Fin n → ℝ) : ExB d J := (w.1, w.2, mkH β (skt (lf ev t ++ unB Go)), Go)
open Classical in
/-- the glued history, for a raw label -/
def gl (Q : Box) (Gi : Finset (MkB d J)) (e : ExB d J) (γ : KT d) {n : ℕ} (ev : Fin n → EvT d) (s : Fin n → ℝ) : Hs d := mkH (fun x => if seam Q J x then γ x else e.2.2.1.1.2.1 x) (skt (acs e.2.2.1 ++ lf ev s ++ unB Gi))
variable (P : Params) (g : ℝ)
/-- density of `μ_G` -/
def dens (J : ℕ) (ω : Hs d) : ℝ≥0∞ := er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True))
lemma dens_split (hg : 0 ≤ g) (Q : Box) (ω : Hs d) : dens P g J ω = Din P g Q J ω * Dou P g Q J ω := by
  classical
  have nn := FH.PD.am_nn (d := d) P (g := g) hg
  unfold dens Din Dou
  show ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun i _ => by split_ifs <;> [exact nn _; norm_num]) (Real.exp_pos _).le), mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Real.exp_add, ocR_split ω Q]
  congr 2
  · exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  · congr 1; ring
open Classical in
/-- exterior density as a function of the record -/
def Xd (Q : Box) (J : ℕ) [NeZero J] (e : ExB d J) : ℝ≥0∞ := if Aok Q J e then Dou P g Q J (star Q e) else 0
open Classical in
def Wd (J : ℕ) (H : Hs d → ℝ≥0∞) (ω : Hs d) : ℝ≥0∞ := if Can J ω ∧ cls J ω then dens P g J ω * H ω else 0
/-- interior label conditions -/
def Lc (Q : Box) (J : ℕ) (γ : KT d) {n : ℕ} (ev : Fin n → EvT d) (s : Fin n → ℝ) : Prop := (∀ x, ¬ seam Q J x → γ x = .e) ∧ ∀ i, inA Q J (s i, (Sum.inl (ev i) : Ac d))
open Classical in
def Rr (Q : Box) (Gi Go : Finset (MkB d J)) (H : Hs d → ℝ≥0∞) (β γ : KT d) {k l : ℕ} (e1 : Fin k → EvT d) (e2 : Fin l → EvT d) (s : Fin k → ℝ) (t : Fin l → ℝ) (w : KT d × KT d) : ℝ≥0∞ :=
  Xd P g Q J (Er Go w β e2 t) * if Rok Q (Er Go w β e2 t) then if Lc Q J γ e1 s then Kf P g Q H (Er Go w β e2 t) (gl Q Gi (Er Go w β e2 t) γ e1 s) else 0 else 0
open Classical in
/-- the word at time 0 -/
def wj (Q : Box) (J : ℕ) (β γ : KT d) : KT d := fun x => if seam Q J x then γ x else β x
variable {P g}
open Classical in
theorem pw (hg : 0 ≤ g) {Q : Box} (hl : Q.len < J) {Gi Go : Finset (MkB d J)} (hi : ∀ z ∈ Gi, 0 < dep Q z.cell) (ho : ∀ z ∈ Go, z.cell ∉ cls' (d := d) (J := J) Q) (H : Hs d → ℝ≥0∞)
    (β γ : KT d) {k l : ℕ} (e1 : Fin k → EvT d) (e2 : Fin l → EvT d) (s : Fin k → ℝ) (t : Fin l → ℝ) :
    ∑' w, Rr P g Q Gi Go H β γ e1 e2 s t w = if ((∀ x, seam Q J x → β x = .e) ∧ (∀ x, ¬ seam Q J x → γ x = .e)) ∧ (∀ i, inA Q J (s i, (Sum.inl (e1 i) : Ac d))) ∧ ∀ i, ¬ inA Q J (t i, (Sum.inl (e2 i) : Ac d)) then
      Wd P g J H (mkH (wj Q J β γ) (skt (lf e1 s ++ lf e2 t ++ unB (Gi ∪ Go)))) else 0 := by
  have dj : Disjoint Gi Go := Finset.disjoint_left.2 fun z h h' => ho z h' (dep_cls (hi z h))
  have Gf : (Go.filter fun z => ¬ 0 < dep Q z.cell) = Go := Finset.filter_true_of_mem fun z hz q => ho z hz (dep_cls q)
  have mi : ∀ a ∈ unB Gi, inA Q J a := fun a ha => by
    obtain ⟨z, h1, h2⟩ := mem_unB.1 ha; exact mark_in h2 (hi z h1) fun x t h0 h1 h => dep_in Q x t h0 h1 h
  have mo : ∀ a ∈ unB Go, ¬ inA Q J a := fun a ha => by obtain ⟨z, h1, h2⟩ := mem_unB.1 ha; exact mark_out h2 (ho z h1)
  have aE : ∀ w, acs (Er Go w β e2 t).2.2.1 = skt (lf e2 t ++ unB Go) := fun w => acs_mkH' _ _
  have mE : ∀ w a, a ∈ acs (Er Go w β e2 t).2.2.1 ↔ a ∈ lf e2 t ∨ a ∈ unB Go := fun w a => by rw [aE, (skt_pm _).mem_iff, List.mem_append]
  by_cases hC : ((∀ x, seam Q J x → β x = .e) ∧ (∀ x, ¬ seam Q J x → γ x = .e)) ∧ (∀ i, inA Q J (s i, (Sum.inl (e1 i) : Ac d))) ∧ ∀ i, ¬ inA Q J (t i, (Sum.inl (e2 i) : Ac d))
  swap
  · rw [if_neg hC]
    refine ENNReal.tsum_eq_zero.2 fun w => ?_
    unfold Rr
    by_cases r : Rok Q (Er Go w β e2 t)
    · by_cases r' : Lc Q J γ e1 s
      · exact absurd ⟨⟨r.sm, r'.1⟩, r'.2, fun i => Rok.out r _ ((mE w _).2 (.inl (mem_lf.2 ⟨i, rfl⟩)))⟩ hC
      · rw [if_neg r', ite_self, mul_zero]
    · rw [if_neg r, mul_zero]
  rw [if_pos hC]
  obtain ⟨⟨hβ, hγ⟩, hs, ht⟩ := hC
  have hL : Lc Q J γ e1 s := ⟨hγ, hs⟩
  set ω := mkH (wj Q J β γ) (skt (lf e1 s ++ lf e2 t ++ unB (Gi ∪ Go))) with hω
  have pω : (acs ω).Perm (lf e1 s ++ lf e2 t ++ (unB Gi ++ unB Go)) := by
    rw [hω, acs_mkH']; exact (skt_pm _).trans ((unB_union dj).append_left _)
  have gω : ∀ w, gl Q Gi (Er Go w β e2 t) γ e1 s = ω := fun w => by
    unfold gl; rw [hω]
    show mkH (wj Q J β γ) _ = _
    congr 1
    refine skt_unique ?_ (skt_pw _)
    refine List.Perm.trans ?_ ((skt_pm _).trans ((unB_union dj).append_left _)).symm
    have h : ((skt (lf e2 t ++ unB Go) : List _) : Multiset (ℝ × Ac d)) = ↑(lf e2 t ++ unB Go) := Multiset.coe_eq_coe.2 (skt_pm _)
    rw [aE, ← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add] at h ⊢
    rw [h]; abel
  have mω : ∀ a, a ∈ acs ω ↔ (a ∈ lf e1 s ∨ a ∈ lf e2 t) ∨ a ∈ unB Gi ∨ a ∈ unB Go := fun a => by rw [pω.mem_iff, List.mem_append, List.mem_append, List.mem_append]
  have is : ∀ a ∈ lf e1 s, inA Q J a := fun a ha => by obtain ⟨i, rfl⟩ := mem_lf.1 ha; exact hs i
  have it : ∀ a ∈ lf e2 t, ¬ inA Q J a := fun a ha => by obtain ⟨i, rfl⟩ := mem_lf.1 ha; exact ht i
  have exω : ∀ w a, ¬ inA Q J a → (a ∈ acs ω ↔ a ∈ acs (Er Go w β e2 t).2.2.1) := fun w a ha => by
    rw [mω, mE]
    constructor
    · rintro ((h | h) | h | h)
      · exact absurd (is a h) ha
      · exact .inl h
      · exact absurd (mi a h) ha
      · exact .inr h
    · rintro (h | h)
      · exact .inl (.inr h)
      · exact .inr (.inr h)
  have wω : ω.1.2.1 = wj Q J β γ := rfl
  have wo : ∀ w x, ¬ seam Q J x → ω.1.2.1 x = (Er Go w β e2 t).2.2.1.1.2.1 x := fun w x hx => if_neg hx
  -- the record of `ω`
  have rcd : ∀ w, Can J ω → Rok Q (Er Go w β e2 t) → Kin Q J w.1 w.2 ω → extC Q ω Go = Er Go w β e2 t := fun w hc hR hK => ext_eq hc hR (exω w) (wo w) hK.2.1 Gf
  have val : ∀ w, Rr P g Q Gi Go H β γ e1 e2 s t w = Xd P g Q J (Er Go w β e2 t) * if Rok Q (Er Go w β e2 t) then Kf P g Q H (Er Go w β e2 t) ω else 0 := fun w => by unfold Rr; rw [if_pos hL, gω]
  by_cases hW : Can J ω ∧ cls J ω
  swap
  · unfold Wd; rw [if_neg hW]
    refine ENNReal.tsum_eq_zero.2 fun w => ?_
    rw [val]
    by_cases r : Rok Q (Er Go w β e2 t)
    · rw [if_pos r]; unfold Kf Xd
      by_cases q : Can J ω ∧ Kin Q J (Er Go w β e2 t).1 (Er Go w β e2 t).2.1 ω
      · by_cases a : Aok Q J (Er Go w β e2 t)
        · have B := (Aok_iff hl q.1 r (rcd w q.1 r q.2)).1 a
          refine absurd ⟨q.1, fun i x p hp _ => ?_, fun x => ?_⟩ hW
          · by_cases c : inS Q x ∧ inT Q J (ω.2 i)
            · exact q.2.1 i x p hp c
            · exact B.1 i x p hp c
          · by_cases c : seam Q J x
            · exact q.2.2.2 x c
            · exact B.2 x c
        · rw [if_neg a, zero_mul]
      · rw [if_neg q, mul_zero]
    · rw [if_neg r, mul_zero]
  obtain ⟨hc, hcl⟩ := hW
  let w' : KT d × KT d := ((extC Q ω Go).1, (extC Q ω Go).2.1)
  have E' : extC Q ω Go = Er Go w' β e2 t := by
    have h1 : (fun x => if seam Q J x then .e else ω.1.2.1 x) = β := funext fun x => by
      by_cases q : seam Q J x
      · rw [if_pos q, hβ x q]
      · rw [if_neg q]; exact if_neg q
    have h2 : (acs ω).filter (fun a => ¬ inA Q J a) = skt (lf e2 t ++ unB Go) := by
      refine (skt_unique ?_ (((srt_pw hc).filter _).imp fun q => le_of_lt q)).symm
      refine (List.Perm.trans (pω.filter _) ?_).symm
      have f1 : (lf e1 s).filter (fun a => decide (¬ inA Q J a)) = [] := List.filter_eq_nil_iff.2 fun a ha => by rw [decide_eq_true_iff]; exact fun q => q (is a ha)
      have f2 : (lf e2 t).filter (fun a => decide (¬ inA Q J a)) = lf e2 t := List.filter_eq_self.2 fun a ha => by rw [decide_eq_true_iff]; exact it a ha
      have f3 : (unB Gi).filter (fun a => decide (¬ inA Q J a)) = [] := List.filter_eq_nil_iff.2 fun a ha => by rw [decide_eq_true_iff]; exact fun q => q (mi a ha)
      have f4 : (unB Go).filter (fun a => decide (¬ inA Q J a)) = unB Go := List.filter_eq_self.2 fun a ha => by rw [decide_eq_true_iff]; exact mo a ha
      rw [List.filter_append, List.filter_append, List.filter_append, f1, f2, f3, f4]; rfl
    unfold extC Er; rw [h1, h2, Gf]; rfl
  have R' : Rok Q (Er Go w' β e2 t) := E' ▸ Rok_ext Q ⟨ω, hc⟩ Go
  have K' : Kin Q J w'.1 w'.2 ω := ⟨fun i x p hp _ => hcl.1 i x p hp trivial, fun x hx => ⟨(if_pos hx).symm, (if_pos hx).symm⟩, fun x _ => hcl.2 x⟩
  have A' : Aok Q J (Er Go w' β e2 t) := (Aok_iff hl hc R' E').2 ⟨fun i x p hp _ => hcl.1 i x p hp trivial, fun x _ => hcl.2 x⟩
  rw [tsum_eq_single w' fun w hw => ?_]
  · rw [val, if_pos R']; unfold Xd Kf Wd
    rw [if_pos A', if_pos (⟨hc, K'⟩ : Can J ω ∧ Kin Q J (Er Go w' β e2 t).1 (Er Go w' β e2 t).2.1 ω), if_pos ⟨hc, hcl⟩, ← Dou_congr P g hl hc (star_can hl R') (star_same hl R' E'), dens_split P g hg Q ω]
    ring
  · rw [val]
    by_cases r : Rok Q (Er Go w β e2 t)
    · rw [if_pos r]; unfold Kf
      by_cases q : Can J ω ∧ Kin Q J (Er Go w β e2 t).1 (Er Go w β e2 t).2.1 ω
      · have := (rcd w hc r q.2).symm.trans E'
        have q1 : w.1 = w'.1 := congrArg (fun e : ExB d J => e.1) this
        have q2 : w.2 = w'.2 := congrArg (fun e : ExB d J => e.2.1) this
        exact absurd (Prod.ext_iff.2 ⟨q1, q2⟩) hw
      · rw [if_neg q, mul_zero]
    · rw [if_neg r, mul_zero]
end FH.R6
#print axioms FH.R6.pw
