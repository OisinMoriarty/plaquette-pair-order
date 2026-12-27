/-
FH.W14_Tied. The tie between the operator O of an event probe and its slopes (ρ, τ) on the histories.

`Tied`: D.τ O(D.τ s) e, in the site basis, has the entries of the generator with every ordinary rate multiplied by ρ s · e and
every letter entry multiplied by τ s · e (skew letters included: at zero skew field their weight is 0 + τ).
`Tied` is stable under the indicator of a time bin (`tied_cut`: cutO, cutV, cutM) and under time-dependent
coefficients (`tied_mul`); it does not mention the readout times, so T may be U x T.
`tied_a`: it HOLDS for O = J_e (`HI.Je`), all bonds of both axes, with ρ = i u, τ = i w, (u,w) = `coupA`.
-/
import FH.W14_Couple
import FH.W13_Junction
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.W14
open Classical FH.PC FH.PD FH.C86Q

/-- an operator of the model on the shape of the torus -/
def opS (d : ℕ) [NeZero d] (O : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) : M2 (FHG.tor d) :=
  O.submatrix (fun p => (fun x => p.1 (vP d x), fun x => p.2 (vP d x))) fun p => (fun x => p.1 (vP d x), fun x => p.2 (vP d x))

section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d : ℕ) [NeZero d] {E : Type}

/-- the vertex of a letter at an entry -/
def vtx (l : Lt (FHG.tor d)) (β α : Sl d → b.Λ) : (Ysy b ε hor d).V :=
  (l, FH.PB.onX b d (l.X D) α, FH.PB.onX b d (l.X D) β)

/-- the generator without its diagonal, ordinary rates times ro, entries of the letters times ve -/
def genW (ro : Ac d → ℂ) (ve : (Ysy b ε hor d).V → ℂ) (β α : Sl d → b.Λ) : ℂ :=
  (∑ a : EvT d, if stL b (Sum.inl a : Ac d) α = some β then (rt P 0 FHG.Fld.zero a.1 : ℂ) * ro (.inl a) else 0) +
    ∑' l : Lt (FHG.tor d), (D.τ : ℂ) * sit b (FHG.tor d) (l.mat D ε hor) β α * ve (vtx b ε hor d l β α)

/-- **the tie** -/
def Tied (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop :=
  ∀ s e β α, (D.τ : ℂ) * sit b (FHG.tor d) (opS d (O (D.τ * s) e)) β α =
    genW b ε P hor d (fun a => ρ s a e) (fun v => τ s v e) β α

variable {b ε P hor d}
theorem genW_smul (c : ℂ) (ro : Ac d → ℂ) (ve : (Ysy b ε hor d).V → ℂ) (β α : Sl d → b.Λ) :
    genW b ε P hor d (fun a => c * ro a) (fun v => c * ve v) β α = c * genW b ε P hor d ro ve β α := by
  unfold genW; rw [mul_add, Finset.mul_sum, ← tsum_mul_left]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  · exact tsum_congr fun l => by ring

theorem opS_smul (c : ℂ) (O : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) : opS d (c • O) = c • opS d O := rfl

variable {O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

theorem tied_mul (hD : D.Good) {E' : Type} (h : Tied b ε P hor d O ρ τ) (f : ℝ → E' → ℂ) (g : E' → E) :
    Tied b ε P hor d (fun r e => f (r / D.τ) e • O r (g e)) (fun s a e => f s e * ρ s a (g e)) (fun s v e => f s e * τ s v (g e)) := fun s e β α => by
  dsimp only
  rw [genW_smul, ← h s (g e) β α, mul_div_cancel_left₀ _ hD.τpos.ne', opS_smul, sit_smul', Matrix.smul_apply, smul_eq_mul]; ring

/-- **stable under a time bin**, in the form in which it is used -/
theorem tied_cut (hD : D.Good) (h : Tied b ε P hor d O ρ τ) {m : ℕ} (I : Fin m → Set ℝ) :
    Tied b ε P hor d (FH.Q84.Need.cutM d O D I) (FH.Q84.Need.cutO d ρ I) (FH.Q84.Need.cutV b ε hor d τ I) := by
  have k := tied_mul hD h (fun s (e : Fin m × E) => if s ∈ I e.1 then 1 else 0) Prod.snd
  have e1 : FH.Q84.Need.cutM d O D I = fun r e => (if r / D.τ ∈ I e.1 then (1:ℂ) else 0) • O r e.2 := by
    funext r e; unfold FH.Q84.Need.cutM; split_ifs <;> simp
  have e2 : FH.Q84.Need.cutO d ρ I = fun s a e => (if s ∈ I e.1 then (1:ℂ) else 0) * ρ s a e.2 := by
    funext s a e; unfold FH.Q84.Need.cutO; split_ifs <;> simp
  have e3 : FH.Q84.Need.cutV b ε hor d τ I = fun s v e => (if s ∈ I e.1 then (1:ℂ) else 0) * τ s v e.2 := by
    funext s v e; unfold FH.Q84.Need.cutV; split_ifs <;> simp
  rw [e1, e2, e3]; exact k
end

/-! ## the a-probe -/
section a
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d : ℕ) [NeZero d]

theorem opS_Je (h₂ : 2 ≤ d) (i : Link d) : opS d (Je D.bF i) = JeM D (lkB d h₂ i) := by
  cases d with
  | zero => omega
  | succ n =>
    have c : ∀ X Y : FOp (n + 1), l1 X * l2 Y = l2 Y * l1 X := FH.PB.k12
    have s1 : ∀ X : FOp (n + 1), (l1 X)ᴴ = l1 Xᴴ := fun X => by unfold l1; rw [conjTranspose_kronecker, conjTranspose_one]
    have s2 : ∀ X : FOp (n + 1), (l2 X)ᴴ = l2 Xᴴ := fun X => by unfold l2; rw [conjTranspose_kronecker, conjTranspose_one]
    show Je D.bF i = _
    unfold JeM; rw [lkB_sn, lkB_fs]
    show _ = (-Complex.I) • (Cxy D (S := HI.Site (n + 1)) i.snd i.fst - (Cxy D (S := HI.Site (n + 1)) i.snd i.fst)ᴴ)
    unfold Cxy Je
    simp only [conjTranspose_add, conjTranspose_mul, s1, s2, conjTranspose_conjTranspose, c]
    module

/-- the free events with a weight on one bond -/
theorem ev_bond (h₂ : 2 ≤ d) (i : Link d) (F : FreeEvent → ℝ) (hF : ∀ (e : Link d) q, e ≠ i → F (ie (.inl (e,q) : PA.Ix d)) = 0)
    (hP : ∀ x q, F (ie (.inr (x,q) : PA.Ix d)) = 0) (β α : Sl d → b.Λ) :
    (∑ a : EvT d, if stL b (Sum.inl a : Ac d) α = some β then F a.1 else 0) =
      if (∀ x : Pl d, x = vP d i.fst ∨ x = vP d i.snd → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ (x = vP d i.fst ∨ x = vP d i.snd) → β x = α x then
        (if ordMove (b.prox (α (vP d i.fst))) (b.prox (α (vP d i.snd))) (b.prox (β (vP d i.fst))) (b.prox (β (vP d i.snd))) = true then
          F (ie (.inl (i, b.prox (α (vP d i.fst)), b.prox (α (vP d i.snd)), b.prox (β (vP d i.fst)), b.prox (β (vP d i.snd))) : PA.Ix d)) else 0) else 0 := by
  let G : FreeEvent → ℝ := fun e => if h : e ∈ evo d then (if stL b (Sum.inl ⟨e, h⟩ : Ac d) α = some β then F e else 0) else 0
  have mem : ∀ j : PA.Ix d, oi j → ie j ∈ evo d := fun j hj => by rw [evo_ix]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
  have g0 : ∀ j : PA.Ix d, F (ie j) = 0 → (if oi j then G (ie j) else 0) = 0 := fun j h => by
    split_ifs with o
    · simp only [G]; rw [dif_pos (mem _ o), h, ite_self]
    · rfl
  have e0 : (∑ a : EvT d, if stL b (Sum.inl a : Ac d) α = some β then F a.1 else 0) = ∑ a : EvT d, G a.1 :=
    Finset.sum_congr rfl fun a _ => by simp only [G]; rw [dif_pos a.2]
  rw [e0, sum_evo, sum_ix, Finset.sum_eq_zero (s := (Finset.univ : Finset (HI.Site d))) fun x _ => Finset.sum_eq_zero fun q _ => g0 _ (hP x q), add_zero,
    Finset.sum_eq_single i (fun e _ he => Finset.sum_eq_zero fun q _ => g0 _ (hF e q he)) fun h => absurd (Finset.mem_univ _) h]
  have ne : vP d i.fst ≠ vP d i.snd := fun h => fs_ne2 h₂ i ((vP d).injective h)
  have key : ∀ a c a' c' : Letter, (fT (ie (.inl (i, a, c, a', c') : PA.Ix d)) (lp b α) = some (lp b β)) ↔
      (∀ x : Pl d, ¬ (x = vP d i.fst ∨ x = vP d i.snd) → lp b β x = lp b α x) ∧ a = b.prox (α (vP d i.fst)) ∧ c = b.prox (α (vP d i.snd)) ∧ a' = b.prox (β (vP d i.fst)) ∧ c' = b.prox (β (vP d i.snd)) := by
    intro a c a' c'
    unfold ie; rw [fT_move h₂]
    constructor
    · intro h; split_ifs at h with h1
      have h := Option.some.inj h
      refine ⟨fun x hx => ?_, h1.1.symm, h1.2.symm, ?_, ?_⟩
      · have := congrFun h x; push_neg at hx
        rw [Function.update_of_ne hx.2, Function.update_of_ne hx.1] at this; exact this.symm
      · have := congrFun h (vP d i.fst); rwa [Function.update_of_ne ne, Function.update_self] at this
      · have := congrFun h (vP d i.snd); rwa [Function.update_self] at this
    · rintro ⟨h, rfl, rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]; congr 1; funext x
      by_cases x1 : x = vP d i.snd
      · subst x1; rw [Function.update_self]; rfl
      · rw [Function.update_of_ne x1]
        by_cases x2 : x = vP d i.fst
        · subst x2; rw [Function.update_self]; rfl
        · rw [Function.update_of_ne x2, h x (by tauto)]
  split_ifs with W o
  · rw [Finset.sum_eq_single (b.prox (α (vP d i.fst)), b.prox (α (vP d i.snd)), b.prox (β (vP d i.fst)), b.prox (β (vP d i.snd)))]
    · have o' : oi (.inl (i, b.prox (α (vP d i.fst)), b.prox (α (vP d i.snd)), b.prox (β (vP d i.fst)), b.prox (β (vP d i.snd))) : PA.Ix d) := o
      rw [if_pos o']; simp only [G]; rw [dif_pos (mem _ o'), if_pos]
      refine (stL_iff b h₂ _ α β).2 ⟨fun x hx => W.1 x ((tch_mv h₂ i _ _ x).1 hx), fun x hx => W.2 x fun k => hx ((tch_mv h₂ i _ _ x).2 k), ?_⟩
      exact (key _ _ _ _).2 ⟨fun x hx => congrArg b.prox (W.2 x hx), rfl, rfl, rfl, rfl⟩
    · rintro ⟨a, c, a', c'⟩ - hq
      split_ifs with o1
      · simp only [G]; rw [dif_pos (mem _ o1), if_neg]
        intro k; obtain ⟨-, rfl, rfl, rfl, rfl⟩ := (key _ _ _ _).1 ((stL_iff b h₂ _ α β).1 k).2.2
        exact hq rfl
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨a, c, a', c'⟩ := q
    split_ifs with o1
    · simp only [G]; rw [dif_pos (mem _ o1), if_neg]
      intro k; obtain ⟨-, rfl, rfl, rfl, rfl⟩ := (key _ _ _ _).1 ((stL_iff b h₂ _ α β).1 k).2.2
      exact o o1
    · rfl
  · refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with o1
    · simp only [G]; rw [dif_pos (mem _ o1), if_neg]
      intro k; obtain ⟨k1, k2, -⟩ := (stL_iff b h₂ _ α β).1 k
      exact W ⟨fun x hx => k1 x ((tch_mv h₂ i q _ x).2 hx), fun x hx => k2 x fun k => hx ((tch_mv h₂ i q _ x).1 k)⟩
    · rfl

/-- **the a-probe is tied to J_e** -/
theorem tied_a (hD : D.Good) (hτ : P.τ = D.τ) (h₂ : 2 ≤ d) :
    Tied b ε P hor d (fun _ (i : Link d) => Je D.bF i) (fun _ a i => Complex.I * ((coupA b ε hor d h₂).u a i : ℂ))
      (fun _ v i => Complex.I * ((coupA b ε hor d h₂).w v i : ℂ)) := by
  intro _ i β α
  dsimp only
  have ne : bfs (lkB d h₂ i) ≠ bsn (lkB d h₂ i) := by
    rw [lkB_fs, lkB_sn]; exact fun h => fs_ne2 h₂ i ((vP d).injective h)
  have m : ∀ x : (FHG.tor d).V, x ∈ PA.Xe (FHG.tor d) (lkB d h₂ i) ↔ x = vP d i.fst ∨ x = vP d i.snd := fun x => by
    unfold PA.Xe; rw [Finset.mem_insert, Finset.mem_singleton, lkB_fs, lkB_sn]; exact Iff.rfl
  rw [opS_Je d h₂ i, ← JeM_split hD (lkB d h₂ i), sit_add', Matrix.add_apply, fail_entry b ε hor hD _ ne, succ_entry b hD _ ne, mul_add, add_comm]
  unfold genW
  congr 1
  · let F : FreeEvent → ℝ := fun e => match e with
      | .move x h a c a' c' => P.τ / 2 * (if i = ((vP d).symm (tp d x), !h) then -FHG.skw h (.move x h a c a' c') else 0)
      | .pin .. => 0
    have r0 : ∀ e : FreeEvent, rt P 0 FHG.Fld.zero e = amplitude P 0 e := fun e => by
      have : dsp FHG.Fld.zero e = 0 := by cases e <;> simp [dsp, FHG.Fld.zero]
      unfold rt; rw [this, Real.exp_zero, show FHG.Fld.zero.s = 0 from rfl]; ring
    have e1 : (∑ a : EvT d, if stL b (Sum.inl a : Ac d) α = some β then (rt P 0 FHG.Fld.zero a.1 : ℂ) * (Complex.I * ((coupA b ε hor d h₂).u (.inl a) i : ℂ)) else 0) =
        Complex.I * ((∑ a : EvT d, if stL b (Sum.inl a : Ac d) α = some β then F a.1 else 0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [r0]
      obtain ⟨e, he⟩ := a
      cases e with
      | move x h a c a' c' =>
        change (if _ then ((P.τ / 2 : ℝ) : ℂ) * (Complex.I * ((if i = ((vP d).symm (tp d x), !h) then -FHG.skw h (.move x h a c a' c') else 0 : ℝ) : ℂ)) else 0) = _
        simp only [F]
        split_ifs <;> push_cast <;> ring
      | pin x a a' =>
        change (if _ then _ * (Complex.I * ((0:ℝ) : ℂ)) else 0) = _
        split_ifs <;> simp [F]
    have at' : ∀ (e : Link d) q, F (ie (.inl (e,q) : PA.Ix d)) = P.τ / 2 * (if i = e then -FHG.skw (!e.2) (ie (.inl (e,q) : PA.Ix d)) else 0) := fun e q => by
      obtain ⟨a, c, a', c'⟩ := q
      change P.τ / 2 * (if i = ((vP d).symm (PA.tp d (PA.pt (vP d e.fst))), !!e.2) then _ else 0) = _
      rw [tp_pt, Equiv.symm_apply_apply, Bool.not_not]; rfl
    rw [e1, ev_bond b d h₂ i F (fun e q he => by rw [at', if_neg fun k => he k.symm, mul_zero]) (fun _ _ => rfl), at', if_pos rfl]
    have c : (((∀ x ∈ PA.Xe (FHG.tor d) (lkB d h₂ i), b.succ (β x) = true) ∧ ∀ x ∈ PA.Xe (FHG.tor d) (lkB d h₂ i), b.succ (α x) = true) ∧ ∀ z, z ∉ PA.Xe (FHG.tor d) (lkB d h₂ i) → β z = α z) ↔
        ((∀ x : Pl d, x = vP d i.fst ∨ x = vP d i.snd → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ (x = vP d i.fst ∨ x = vP d i.snd) → β x = α x) :=
      ⟨fun h => ⟨fun x hx => ⟨h.1.2 x ((m x).2 hx), h.1.1 x ((m x).2 hx)⟩, fun x hx => h.2 x fun k => hx ((m x).1 k)⟩,
        fun h => ⟨⟨fun x hx => (h.1 x ((m x).1 hx)).2, fun x hx => (h.1 x ((m x).1 hx)).1⟩, fun x hx => h.2 x fun k => hx ((m x).2 k)⟩⟩
    rw [if_congr c rfl rfl, lkB_fs, lkB_sn, hτ]
    have sk : ∀ (h : Bool) (x : FH.Site) (a c a' c' : Letter), FHG.skw h (.move x h a c a' c') = FHG.skw h (.move (0,0) h a c a' c') := fun _ _ _ _ _ _ => rfl
    by_cases W : (∀ x : Pl d, x = vP d i.fst ∨ x = vP d i.snd → b.succ (α x) = true ∧ b.succ (β x) = true) ∧ ∀ x : Pl d, ¬ (x = vP d i.fst ∨ x = vP d i.snd) → β x = α x
    · rw [if_pos W, if_pos W]
      by_cases o : ordMove (b.prox (α (vP d i.fst))) (b.prox (α (vP d i.snd))) (b.prox (β (vP d i.fst))) (b.prox (β (vP d i.snd))) = true
      · have o1 : ordMove (b.prox (α (vE d i.fst))) (b.prox (α (vE d i.snd))) (b.prox (β (vE d i.fst))) (b.prox (β (vE d i.snd))) = true := o
        rw [if_pos o, if_pos o1]
        change (D.τ : ℂ) * (Complex.I * ((-FHG.skw (!i.2) (.move (0,0) (!i.2) (b.prox (α (vP d i.fst))) (b.prox (α (vP d i.snd))) (b.prox (β (vP d i.fst))) (b.prox (β (vP d i.snd)))) / 2 : ℝ) : ℂ)) =
          Complex.I * ((D.τ / 2 * -FHG.skw (!i.2) (.move (PA.pt (vP d i.fst)) (!i.2) (b.prox (α (vP d i.fst))) (b.prox (α (vP d i.snd))) (b.prox (β (vP d i.fst))) (b.prox (β (vP d i.snd)))) : ℝ) : ℂ)
        rw [sk _ (PA.pt _)]; push_cast; ring
      · have o1 : ¬ ordMove (b.prox (α (vE d i.fst))) (b.prox (α (vE d i.snd))) (b.prox (β (vE d i.fst))) (b.prox (β (vE d i.snd))) = true := o
        rw [if_neg o, if_neg o1]; simp
    · rw [if_neg W, if_neg W]; simp
  · have sup : ∀ l : Lt (FHG.tor d), l ∉ ({exL (lkB d h₂ i) true, exL (lkB d h₂ i) false} : Finset (Lt (FHG.tor d))) →
        (D.τ : ℂ) * sit b (FHG.tor d) (l.mat D ε hor) β α * (Complex.I * ((coupA b ε hor d h₂).w (vtx b ε hor d l β α) i : ℂ)) = 0 := fun l hl => by
      have : wA b ε hor d h₂ (vtx b ε hor d l β α) i = 0 := by
        unfold wA; split
        · rename_i e t q
          change l = _ at q
          refine if_neg fun k => hl ?_
          rw [q, k]; cases t <;> simp
        · rfl
      change _ * (Complex.I * ((wA b ε hor d h₂ (vtx b ε hor d l β α) i : ℝ) : ℂ)) = 0
      rw [this]; simp
    rw [tsum_eq_sum sup, Finset.sum_pair (by simp), Fintype.sum_bool]
    have w : ∀ t, (coupA b ε hor d h₂).w (vtx b ε hor d (exL (lkB d h₂ i) t) β α) i = wx b (lkB d h₂ i) t β α := fun t => by
      change (if lkB d h₂ i = lkB d h₂ i then wx b (lkB d h₂ i) t (FH.PB.onX b d (PA.Xe _ (lkB d h₂ i)) β) (FH.PB.onX b d (PA.Xe _ (lkB d h₂ i)) α) else 0) = _
      rw [if_pos rfl]; unfold wx FH.PB.onX
      have z : bfs (lkB d h₂ i) ∈ PA.Xe (FHG.tor d) (lkB d h₂ i) := Finset.mem_insert_self _ _
      simp only [if_pos z]
    rw [w, w]; ring
end a
#print axioms tied_cut
#print axioms tied_a
end FH.W14
