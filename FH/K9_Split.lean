/-
K9_Split. Locality and bounds of the pieces of (H19) at one retained history,
and the identity `split`: all bins and signs = bare + (i) + (ii) + (iii) + (iv)
+ errors of the replacement of the density times.
-/
import FH.K9_Pieces

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K9
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S
open FH.V84K (LDom Tz KK two DenLoc cl cl_units)
open FH.Q84.Need (cutO cutV)
open FH.K8 (dc dc_mem)

theorem avB_add (g g' : Bool → Bool → ℂ) : avB g + avB g' = avB fun s s' => g s s' + g' s s' := by
  unfold avB; simp only [Finset.sum_add_distrib]; ring
theorem avB_zero {g : Bool → Bool → ℂ} (h : ∀ s s', g s s' = 0) : avB g = 0 := by
  unfold avB; simp [h]
theorem pull_av {A K I : Type} [Fintype A] [Fintype K] [Fintype I] (g : I → Bool → Bool → K → A → ℂ) :
    ∑ a, avB (fun s s' => ∑ e, ∑ k, g a s s' k e) = avB fun s s' => ∑ e, ∑ k, ∑ a, g a s s' k e := by
  rw [← avB_sum]; congr 1; funext s s'
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_comm

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E]
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {l : Link d → E} {m : ℕ}
  {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a)

/-! ### locality -/
section loc
variable (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) (lv : ∀ s v e, τ s v (l e) = 0)
  (hev : EvLoc b ε P hor d J c R₀ N) (hden : DenLoc b ε P hor d J c R₀ N) (hm : 0 < m) (hd : J ∣ m)
include lo lv hev hden hm hd

omit hev hden in
theorem near_l (k : Fin (m^2)) (e : Link d) :
    Near b ε hor (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) (k,l e) (vP d e.fst) (kc J k) := by
  have M0 : 0 < m^2 := by positivity
  constructor
  · intro s x h
    unfold cutO at h
    dsimp only at h
    split_ifs at h with hs
    · have c1 := FH.K8.bin_cell M0 (dvd_pow hd two_ne_zero) k hs
      refine ⟨c1.1, c1.2, onLink_site fun h0 => h ?_⟩
      rw [lo, h0]; simp
    · exact absurd rfl h
  · intro s v h
    unfold cutV at h
    dsimp only at h
    rw [lv] at h; simp at h

omit hden in
theorem co_leg {s s' : Bool} {k : Fin (m^2)} {a : Lab' b ε P hor d J c R₀ N} {γ : HB d J} (hγ : γ ∈ Tz d J) {e : Link d}
    {v : Slot (C86Z.Coord Bool (Pl d) (Fin (m^2) × E))} (hv : v 0 = some (.inr (k,l e)))
    (h : (e, kc J k) ∉ J86S.legs (book F hF) a) : co b ε P hor J c R₀ N ρ τ m s s' k a γ v = 0 := by
  by_contra hne
  refine h ((J86S.mem_legs _).2 (cl_units ?_))
  by_contra hc
  exact hne (hev _ _ _ _ _ _ (near_l lo lv hm hd k e) a.1 hc γ hγ ∅ _ ⟨0, hv⟩)

omit lo lv hev hm hd in
theorem co_den {s s' : Bool} {k : Fin (m^2)} {a : Lab' b ε P hor d J c R₀ N} {γ : HB d J} (hγ : γ ∈ Tz d J) {x : HI.Site d} {r : Bool} {j : Fin 4}
    {v : Slot (C86Z.Coord Bool (Pl d) (Fin (m^2) × E))} (hv : v j = some (.inl (r,vP d x)))
    (h : (x, dc J (u3 J m s s' k r)) ∉ (book F hF).X a) : co b ε P hor J c R₀ N ρ τ m s s' k a γ v = 0 := by
  by_contra hne
  refine h (cl_units ?_)
  by_contra hc
  have um := u3_mem J m s s' k
  have g := dc_mem (J := J) (um r).1 (um r).2
  exact hne (hden _ um _ _ r (vP d x) _ g.1 g.2 a.1 hc γ hγ ∅ _ ⟨j, hv⟩)

theorem Kl_zero (a : Lab' b ε P hor d J c R₀ N) {γ : HB d J} (hγ : γ ∈ Tz d J) {z : Link d × Fin J} (h : z ∉ J86S.legs (book F hF) a) :
    Kl b ε P hor J c R₀ N ρ τ f o l m a γ z = 0 := avB_zero fun s s' => Finset.sum_eq_zero fun k _ => by
  split_ifs with hk
  · rw [co_leg hF lo lv hev hm hd hγ (e := z.1) (v := s0 l m k z.1) (by simp [s0]) (by rw [hk]; exact h), zero_mul]
  · rfl

theorem Klv_zero (a : Lab' b ε P hor d J c R₀ N) {γ : HB d J} (hγ : γ ∈ Tz d J) {z : Link d × Fin J} {x : J86.Cell d J}
    (h : ¬ (z ∈ J86S.legs (book F hF) a ∧ x ∈ (book F hF).X a)) : Klv b ε P hor J c R₀ N ρ τ f o l m a γ z x = 0 := by
  unfold Klv
  rw [avB_zero, avB_zero, add_zero, mul_zero]
  all_goals
    intro s s'
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    swap
    · rfl
  · by_cases h1 : z ∈ J86S.legs (book F hF) a
    · rw [co_den hF hden hγ (x := x.1) (r := true) (j := 3) (by simp [s3]) (by rw [hk.2]; exact fun q => h ⟨h1, q⟩), zero_mul]
    · rw [co_leg hF lo lv hev hm hd hγ (e := z.1) (v := s3 l m k z.1 x.1) (by simp [s3, s0]) (by rw [hk.1]; exact h1), zero_mul]
  · by_cases h1 : z ∈ J86S.legs (book F hF) a
    · rw [co_den hF hden hγ (x := x.1) (r := false) (j := 1) (by simp [s1]) (by rw [hk.2]; exact fun q => h ⟨h1, q⟩), zero_mul]
    · rw [co_leg hF lo lv hev hm hd hγ (e := z.1) (v := s1 l m k z.1 x.1) (by simp [s1, s0]) (by rw [hk.1]; exact h1), zero_mul]

theorem Kvv_zero (a : Lab' b ε P hor d J c R₀ N) {γ : HB d J} (hγ : γ ∈ Tz d J) {z : Link d × Fin J} {x y : J86.Cell d J}
    (h : ¬ (z ∈ J86S.legs (book F hF) a ∧ x ∈ (book F hF).X a ∧ y ∈ (book F hF).X a)) :
    Kvv b ε P hor J c R₀ N ρ τ l m a γ z x y = 0 := avB_zero fun s s' => Finset.sum_eq_zero fun k _ => by
  split_ifs with hk
  swap
  · rfl
  by_cases h1 : z ∈ J86S.legs (book F hF) a
  · by_cases h2 : x ∈ (book F hF).X a
    · exact co_den hF hden hγ (x := y.1) (r := true) (j := 3) (by simp [s4]) (by rw [hk.2.2]; exact fun q => h ⟨h1, h2, q⟩)
    · exact co_den hF hden hγ (x := x.1) (r := false) (j := 1) (by simp [s4, s1]) (by rw [hk.2.1]; exact h2)
  · exact co_leg hF lo lv hev hm hd hγ (e := z.1) (v := s4 l m k z.1 x.1 y.1) (by simp [s4, s1, s0]) (by rw [hk.1]; exact h1)

theorem Zb_zero (a : Lab' b ε P hor d J c R₀ N) {γ : HB d J} (hγ : γ ∈ Tz d J) {q : Fin J} {e : Link d}
    (h : (e,q) ∉ J86S.legs (book F hF) a) (s s' : Bool) (k : Fin (m^2)) (hk : kc J k = q) :
    co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k e) = 0 :=
  co_leg hF lo lv hev hm hd hγ (e := e) (by simp [s0]) (by rw [hk]; exact h)

set_option maxHeartbeats 2000000 in
/-- **the identity at one history** -/
theorem split [Fintype (Lab' b ε P hor d J c R₀ N)] (hD : D.Good) (h₂ : 2 ≤ d) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    (avB fun s s' => ∑ e, ∑ k, T3 b ε P hor J c R₀ N ρ τ f o l m s s' k e γ) =
      ∑ z, Ab b ε P hor J c R₀ N ρ f o l m z γ + ∑ a, J86S.rate (book F hF) a (Kl b ε P hor J c R₀ N ρ τ f o l m a γ) +
      ∑ a, J86S.lv (book F hF) a f (Klv b ε P hor J c R₀ N ρ τ f o l m a γ) +
      ∑ q, ∑ e, (Xb b ε P hor J c R₀ N ρ τ f l m q e γ + ∑ a, Zb b ε P hor J c R₀ N ρ τ f l m a q e γ) +
      ∑ a, J86S.lvv (book F hF) a f (Kvv b ε P hor J c R₀ N ρ τ l m a γ) +
      (∑ a, Er1 b ε P hor J c R₀ N ρ τ f o l m a γ + ∑ a, Er2 b ε P hor J c R₀ N ρ τ f o l m a γ) := by
  have p1 : ∑ z, Ab b ε P hor J c R₀ N ρ f o l m z γ = avB fun s s' => ∑ e, ∑ k, Sb J ρ f l m k e γ *
      (Ww b ε P hor J c R₀ N f o m false s k e γ * Ww b ε P hor J c R₀ N f o m true s' k e γ) :=
    grp1 (A := Link d) (kc J (m := m)) fun s s' k e => Sb J ρ f l m k e γ *
      (Ww b ε P hor J c R₀ N f o m false s k e γ * Ww b ε P hor J c R₀ N f o m true s' k e γ)
  have p2 : ∑ a, J86S.rate (book F hF) a (Kl b ε P hor J c R₀ N ρ τ f o l m a γ) = avB fun s s' => ∑ e, ∑ k, ∑ a,
      co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k e) * (Wc b ε P hor J c R₀ N f o m false s k e γ * Wc b ε P hor J c R₀ N f o m true s' k e γ) := by
    rw [← pull_av]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Eq.trans ?_ (grp1 (A := Link d) (kc J (m := m)) fun s s' k e => co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k e) *
      (Wc b ε P hor J c R₀ N f o m false s k e γ * Wc b ε P hor J c R₀ N f o m true s' k e γ))
    exact Finset.sum_subset (Finset.subset_univ _) fun z _ hz => Kl_zero hF lo lv hev hden hm hd a hγ hz
  have p3 : ∑ a, J86S.lv (book F hF) a f (Klv b ε P hor J c R₀ N ρ τ f o l m a γ) = avB fun s s' => ∑ e, ∑ k, ∑ a, ∑ x, (f e x : ℂ) *
      (co b ε P hor J c R₀ N ρ τ m s s' k a γ (s1 l m k e x) * Wc b ε P hor J c R₀ N f o m true s' k e γ +
        co b ε P hor J c R₀ N ρ τ m s s' k a γ (s3 l m k e x) * Wc b ε P hor J c R₀ N f o m false s k e γ) := by
    rw [← pull_av]
    refine Finset.sum_congr rfl fun a _ => ?_
    have g1 := grp2 (A := Link d) (X := HI.Site d) (kc J (m := m)) (fun s s' k => dc J (u3 J m s s' k false)) (fun e x => (f e x : ℂ))
      fun s s' k e x => co b ε P hor J c R₀ N ρ τ m s s' k a γ (s1 l m k e x) * Wc b ε P hor J c R₀ N f o m true s' k e γ
    have g2 := grp2 (A := Link d) (X := HI.Site d) (kc J (m := m)) (fun s s' k => dc J (u3 J m s s' k true)) (fun e x => (f e x : ℂ))
      fun s s' k e x => co b ε P hor J c R₀ N ρ τ m s s' k a γ (s3 l m k e x) * Wc b ε P hor J c R₀ N f o m false s k e γ
    have full : J86S.lv (book F hF) a f (Klv b ε P hor J c R₀ N ρ τ f o l m a γ) =
        ∑ z : Link d × Fin J, ∑ x : HI.Site d × Fin J, (2:ℂ) * ((f z.1 x.1 : ℂ) * Klv b ε P hor J c R₀ N ρ τ f o l m a γ z x) := by
      unfold J86S.lv
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).trans (Finset.sum_congr rfl fun z _ =>
        Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_)
      · exact Finset.sum_eq_zero fun x _ => by rw [Klv_zero hF lo lv hev hden hm hd a hγ fun h => hz h.1, mul_zero, mul_zero]
      · rw [Klv_zero hF lo lv hev hden hm hd a hγ fun h => hx h.2, mul_zero, mul_zero]
    rw [full]
    have e : ∀ (z : Link d × Fin J) (x : HI.Site d × Fin J), (2:ℂ) * ((f z.1 x.1 : ℂ) * Klv b ε P hor J c R₀ N ρ τ f o l m a γ z x) = _ + _ :=
      fun z x => by unfold Klv; rw [show ∀ g A B : ℂ, 2 * (g * (2⁻¹ * (A + B))) = g * A + g * B from fun g A B => by ring]
    simp only [e, Finset.sum_add_distrib]
    rw [g1, g2, avB_add]
    congr 1; funext s s'
    simp only [mul_add, Finset.sum_add_distrib]
  have p4 : ∑ q, ∑ e, (Xb b ε P hor J c R₀ N ρ τ f l m q e γ + ∑ a, Zb b ε P hor J c R₀ N ρ τ f l m a q e γ) = avB fun s s' => ∑ e, ∑ k,
      (Sb J ρ f l m k e γ * Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ +
        ∑ a, co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k e) * Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ) := by
    rw [Finset.sum_comm]
    have r (g : Link d → Fin J → ℂ) : ∑ e, ∑ q, g e q = ∑ z : Link d × Fin J, g z.1 z.2 :=
      (Fintype.sum_prod_type (fun z : Link d × Fin J => g z.1 z.2)).symm
    rw [r]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Link d × Fin J)))]
    have g1 := grp1 (A := Link d) (kc J (m := m)) fun s s' k e => Sb J ρ f l m k e γ * Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ
    have g2 (a : Lab' b ε P hor d J c R₀ N) := grp1 (A := Link d) (kc J (m := m)) fun s s' k e =>
      co b ε P hor J c R₀ N ρ τ m s s' k a γ (s0 l m k e) * Gb b ε P hor J c R₀ N ρ τ f l m s s' k e γ
    refine (congrArg₂ (· + ·) g1 ((Finset.sum_congr rfl fun a _ => g2 a).trans (pull_av _))).trans ?_
    rw [avB_add]
  have p5 : ∑ a, J86S.lvv (book F hF) a f (Kvv b ε P hor J c R₀ N ρ τ l m a γ) = avB fun s s' => ∑ e, ∑ k, ∑ a, ∑ x, ∑ y,
      (f e x : ℂ) * ((f e y : ℂ) * co b ε P hor J c R₀ N ρ τ m s s' k a γ (s4 l m k e x y)) := by
    rw [← pull_av]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Eq.trans ?_ (grp3 (A := Link d) (X := HI.Site d) (kc J (m := m)) (fun s s' k => dc J (u3 J m s s' k false))
      (fun s s' k => dc J (u3 J m s s' k true)) (fun e x => (f e x : ℂ)) fun s s' k e x y => co b ε P hor J c R₀ N ρ τ m s s' k a γ (s4 l m k e x y))
    unfold J86S.lvv
    refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).trans (Finset.sum_congr rfl fun z _ =>
      (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).trans (Finset.sum_congr rfl fun x _ =>
      Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_))
    · exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        rw [Kvv_zero hF lo lv hev hden hm hd a hγ fun h => hz h.1, mul_zero, mul_zero]
    · exact Finset.sum_eq_zero fun y _ => by rw [Kvv_zero hF lo lv hev hden hm hd a hγ fun h => hx h.2.1, mul_zero, mul_zero]
    · rw [Kvv_zero hF lo lv hev hden hm hd a hγ fun h => hy h.2.2, mul_zero, mul_zero]
  have p6 : ∑ a, Er1 b ε P hor J c R₀ N ρ τ f o l m a γ = _ := pull_av _
  have p7 : ∑ a, Er2 b ε P hor J c R₀ N ρ τ f o l m a γ = _ := pull_av _
  rw [p1, p2, p3, p4, p5, p6, p7]
  simp only [avB_add]
  congr 1; funext s s'
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  rw [T3_eq hD h₂]
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
end loc
end FH.K9
#print axioms FH.K9.split
