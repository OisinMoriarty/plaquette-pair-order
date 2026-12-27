/-
FH.PD_Cmp: **label paths and letter paths have the same weight** (`core`): along the list of free events and vertices in the order of time, with every vertex expanded into its one-site marks (`exL`), the weight of the label path is the weight of the letter path if the veto holds, and 0 otherwise. The failed labels are prescribed (`VM`). No axioms, no `sorry`.
-/
import FH.PD_WP
import FH.PD_His
open MeasureTheory Matrix FH.AR FH.HI FH.HR FH.HX FH.PA FH.PB
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.PD
section gen
variable {K It : Type} [Fintype K] [DecidableEq K] (F : It → K → Option K) (C : It → ℝ) (a : K → ℝ)
lemma go_t0 (s : ℝ) (T : ℝ) (β : K) : ∀ (l : List (ℝ × It)) (t0 : ℝ) (α : K), go F C a l t0 α T β = Real.exp (-((s - t0) * a α)) * go F C a l s α T β
  | [], t0, α => by
    unfold go; split_ifs
    · rw [← Real.exp_add]; congr 1; ring
    · rw [mul_zero]
  | (r, x) :: l, t0, α => by
    rw [go, go, ← mul_assoc, ← mul_assoc, ← Real.exp_add]; congr 4; ring
lemma go_sc (κ : It → ℝ) (T : ℝ) (β : K) : ∀ (l : List (ℝ × It)) (t0 : ℝ) (α : K), go F (fun x => κ x * C x) a l t0 α T β = (l.map fun p => κ p.2).prod * go F C a l t0 α T β
  | [], t0, α => by simp [go]
  | (r, x) :: l, t0, α => by
    rw [go, go, List.map_cons, List.prod_cons]
    cases F x α with
    | none => simp
    | some γ =>
      show _ * (κ x * C x) * go F (fun x => κ x * C x) a l r γ T β = _ * (_ * _ * go F C a l r γ T β)
      rw [go_sc κ T β l r γ]; ring
end gen
section
variable {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool) {d : ℕ} [NeZero d] (P : Params) (g : ℝ) (y : FHG.Fld)
local notation "𝐘" => Ysy b ε hor d
/-- the mark of a vertex at a site -/
def mkA (v : (𝐘).V) (x : Pl d) : Ac d := .inr ([(x, b.prox (v.2.1 x), b.prox (v.2.2 x))], some (Lt.src v.1), decide (Lt.src v.1 ≠ 0))
lemma tu_mkA (v : (𝐘).V) (x z : Pl d) : tu (mkA b ε hor v x) z = if x = z then some (b.prox (v.2.1 x), b.prox (v.2.2 x)) else none := by
  unfold tu mkA uo; by_cases h : x = z <;> simp [h]
/-- the marks of a vertex in the order of the names -/
def mb (v : (𝐘).V) (s : ℝ) : List (ℝ × Ac d) := ((((𝐘).X v.1).toList : List (Pl d)).mergeSort fun x x' => decide (key (s, mkA b ε hor v x) ≤ key (s, mkA b ε hor v x'))).map fun x => (s, mkA b ε hor v x)
def exL : List (ℝ × ItY b ε hor (d := d)) → List (ℝ × Ac d)
  | [] => []
  | (r, .inl e) :: M => (r, .inl e) :: exL M
  | (s, .inr v) :: M => mb b ε hor v s ++ exL M
def cA : Ac d → ℝ | .inl e => rt P g y e.1 | .inr p => am P g (.inr p : Ac d)
def aA (α : KT d) : ℝ := -(P.τ * P.μ + y.v) * cn α
abbrev Msk (d : ℕ) (b : SBas D) := Sl d → Option b.Λ
open Classical in
def upd (v : (𝐘).V) (η : Msk d b) : Msk d b := fun x => if x ∈ (𝐘).X v.1 then mask (Y := 𝐘) (v.2.2 x) else η x
/-- the failed labels after a list -/
def mrun : List (ℝ × ItY b ε hor (d := d)) → Msk d b → Msk d b
  | [], η => η
  | (_, .inl _) :: M, η => mrun M η
  | (_, .inr v) :: M, η => mrun M (upd b ε hor v η)
/-- the failed labels fit -/
def VM : List (ℝ × ItY b ε hor (d := d)) → Msk d b → Prop
  | [], _ => True
  | (_, .inl _) :: M, η => VM M η
  | (_, .inr v) :: M, η => (∀ x ∈ (𝐘).X v.1, η x = mask (Y := 𝐘) (v.2.1 x)) ∧ VM M (upd b ε hor v η)
/-- no free event touches a failed site -/
def Vet : List (ℝ × ItY b ε hor (d := d)) → Msk d b → Prop
  | [], _ => True
  | (_, .inl e) :: M, η => (∀ x : Pl d, tch (Sum.inl e : Ac d) x → η x = none) ∧ Vet M η
  | (_, .inr v) :: M, η => Vet M (upd b ε hor v η)
lemma msk_n {i : b.Λ} : mask (Y := 𝐘) i = none ↔ b.succ i = true := by
  show (if b.succ i = true then none else some i) = none ↔ _; split_ifs with h <;> simp [h]
lemma prox_f {i : b.Λ} (h : ¬ b.succ i = true) : b.prox i = .e := by
  unfold SBas.prox; exact dif_neg fun k => h (decide_eq_true k)
lemma msk_eq {i j : b.Λ} (h : mask (Y := 𝐘) i = mask (Y := 𝐘) j) : i = j ↔ b.prox i = b.prox j := by
  refine ⟨fun e => by rw [e], fun e => ?_⟩
  by_cases s : b.succ i = true
  · have s' := (msk_n b ε hor (d := d)).1 (h ▸ (msk_n b ε hor (d := d)).2 s); rw [← lab_prox b s, ← lab_prox b s', e]
  · have s' : ¬ b.succ j = true := fun k => s ((msk_n b ε hor (d := d)).1 (h.symm ▸ (msk_n b ε hor (d := d)).2 k))
    have h : (if b.succ i = true then none else some i) = (if b.succ j = true then none else some j) := h
    rw [if_neg s, if_neg s'] at h; exact Option.some.inj h
lemma q_lab (hD : D.Good) (a : Letter) : b.q (b.lab a) = ((a.n : ℤ) : ℝ) := by
  obtain ⟨p, hp⟩ : ∃ p, b.u (b.lab a) p ≠ 0 := by by_contra h; push_neg at h; have := b.ortho (b.lab a) (b.lab a); simp [h] at this
  have nn : ∀ x : Loc, (nocc x : ℤ) = nup x + ndn x := fun x => by exact_mod_cast FH.HR.nocc_split x
  have q0 : (b.nu' (b.lab a) + b.nd' (b.lab a) : ℤ) = (nocc p.1 + nocc p.2 : ℕ) - 4 := by rw [← b.hnu _ p hp, ← b.hnd _ p hp]; push_cast; rw [nn, nn]; ring
  have z : ∀ v w : Loc → ℝ, ((v p.1 : ℂ) * w p.2 ≠ 0) → v p.1 ≠ 0 ∧ w p.2 ≠ 0 := fun v w h => ⟨fun c => h (by simp [c]), fun c => h (by simp [c])⟩
  have t22 : (D.v2 p.1 : ℂ) * D.v2 p.2 ≠ 0 → nocc p.1 + nocc p.2 = 4 := fun h => by rw [nocc2 hD (z _ _ h).1, nocc2 hD (z _ _ h).2]
  have t44 : (D.v4 p.1 : ℂ) * D.v4 p.2 ≠ 0 → nocc p.1 + nocc p.2 = 8 := fun h => by rw [nocc4 hD (z _ _ h).1, nocc4 hD (z _ _ h).2]
  have t42 : (D.v4 p.1 : ℂ) * D.v2 p.2 ≠ 0 → nocc p.1 + nocc p.2 = 6 := fun h => by rw [nocc4 hD (z _ _ h).1, nocc2 hD (z _ _ h).2]
  have t24 : (D.v2 p.1 : ℂ) * D.v4 p.2 ≠ 0 → nocc p.1 + nocc p.2 = 6 := fun h => by rw [nocc2 hD (z _ _ h).1, nocc4 hD (z _ _ h).2]
  have k : (nocc p.1 + nocc p.2 : ℕ) = 4 + 2 * a.n.toNat := by
    cases a
    · rw [b.he] at hp; exact t22 hp
    · rw [b.hd] at hp; exact t44 hp
    · rw [b.hc] at hp; by_contra c; have c : ¬ nocc p.1 + nocc p.2 = 6 := c
      apply hp; rw [not_not.1 fun h => c (t42 h), not_not.1 fun h => c (t24 h)]; simp
    · rw [b.hs] at hp; by_contra c; have c : ¬ nocc p.1 + nocc p.2 = 6 := c
      apply hp; rw [not_not.1 fun h => c (t42 h), not_not.1 fun h => c (t24 h)]; simp
  have k2 : (b.nu' (b.lab a) + b.nd' (b.lab a) : ℤ) = 2 * a.n := by rw [q0, k]; cases a <;> rfl
  have k3 : (b.nu' (b.lab a) + b.nd' (b.lab a) : ℝ) = 2 * (a.n : ℝ) := by exact_mod_cast k2
  unfold SBas.q; rw [k3]; ring
lemma aL_aA (hD : D.Good) (hτ : P.τ = D.τ) (γ : Sl d → b.Λ) : aL b P.μ y γ = aA P y (lp b γ) := by
  unfold aL aA cn; rw [neg_mul, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rw [hτ]; congr 1
    show b.q (γ x) = ((b.prox (γ x)).n : ℝ)
    obtain ⟨l, e⟩ := of_decide_eq_true h
    rw [← e, prox_lab]; exact q_lab b hD l
  · show 0 = (P.τ * P.μ + y.v) * ((b.prox (γ x)).n : ℝ); rw [prox_f b h]; simp [Letter.n]
/-- one block of marks -/
lemma block (s : ℝ) (v : (𝐘).V) (T : ℝ) (β : KT d) (R : List (ℝ × Ac d)) : ∀ (xs : List (Pl d)), xs.Nodup → ∀ α : KT d, open Classical in
    go stA (cA P g y) (aA P y) (xs.map (fun x => (s, mkA b ε hor v x)) ++ R) s α T β =
      (xs.map fun x => cA P g y (mkA b ε hor v x)).prod * if ∀ x ∈ xs, α x = b.prox (v.2.1 x) then go stA (cA P g y) (aA P y) R s (fun z => if z ∈ xs then b.prox (v.2.2 z) else α z) T β else 0
  | [], _, α => by simp
  | x :: xs, hn, α => by
    classical
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.cons_append, go, List.map_cons, List.prod_cons, sub_self, zero_mul, neg_zero, Real.exp_zero, one_mul]
    have st : stA (mkA b ε hor v x) α = if α x = b.prox (v.2.1 x) then some (fun z => if x = z then b.prox (v.2.2 x) else α z) else none := by
      unfold stA
      refine if_congr ?_ (congrArg some (funext fun z => ?_)) rfl
      · constructor
        · intro h; exact h x _ (by rw [tu_mkA, if_pos rfl])
        · intro h z p hp; rw [tu_mkA] at hp; split_ifs at hp with e; subst e; rw [← Option.some.inj hp]; exact h
      · rw [tu_mkA]; split_ifs <;> rfl
    rw [st, mul_assoc]; congr 1
    by_cases h : α x = b.prox (v.2.1 x)
    · rw [if_pos h]; show go _ _ _ _ _ _ _ _ = _
      rw [block s v T β R xs hn.2]
      have c1 : (∀ z ∈ xs, (if x = z then b.prox (v.2.2 x) else α z) = b.prox (v.2.1 z)) ↔ ∀ z ∈ x :: xs, α z = b.prox (v.2.1 z) := by
        constructor
        · intro k z hz; rcases List.mem_cons.1 hz with rfl | hz
          · exact h
          · have := k z hz; rwa [if_neg fun e : x = z => hn.1 (e ▸ hz)] at this
        · intro k z hz; rw [if_neg fun e : x = z => hn.1 (e ▸ hz)]; exact k z (List.mem_cons_of_mem _ hz)
      have c2 : (fun z => if z ∈ xs then b.prox (v.2.2 z) else if x = z then b.prox (v.2.2 x) else α z) = fun z => if z ∈ x :: xs then b.prox (v.2.2 z) else α z := by
        funext z; by_cases k : z ∈ xs
        · rw [if_pos k, if_pos (List.mem_cons_of_mem _ k)]
        · rw [if_neg k]; by_cases e : x = z
          · subst e; rw [if_pos rfl, if_pos (List.mem_cons_self ..)]
          · rw [if_neg e, if_neg fun q => (List.mem_cons.1 q).elim (fun q => e q.symm) k]
      rw [if_congr c1 rfl rfl, c2]
    · rw [if_neg h, if_neg fun k => h (k x (List.mem_cons_self ..)), mul_zero]; rfl
/-- weight of a vertex: the factors of its marks -/
def C2 : ItY b ε hor (d := d) → ℝ | .inl e => rt P g y e.1 | .inr v => ∏ x ∈ (𝐘).X v.1, cA P g y (mkA b ε hor v x)
open Classical in
/-- **labels and letters** -/
theorem core (hD : D.Good) (hτ : P.τ = D.τ) (T : ℝ) (γ' : Sl d → b.Λ) : ∀ (M : List (ℝ × ItY b ε hor (d := d))) (t0 : ℝ) (γ : Sl d → b.Λ), VM b ε hor M (mk (Y := 𝐘) γ) → mk (Y := 𝐘) γ' = mrun b ε hor M (mk (Y := 𝐘) γ) →
    (if Vet b ε hor M (mk (Y := 𝐘) γ) then go stA (cA P g y) (aA P y) (exL b ε hor M) t0 (lp b γ) T (lp b γ') else 0) = go (Fst b ε hor) (C2 b ε hor P g y) (aL b P.μ y) M t0 γ T γ'
  | [], t0, γ, _, hm => by
    have hm : mk (Y := 𝐘) γ' = mk (Y := 𝐘) γ := hm
    rw [if_pos (show Vet b ε hor [] _ from trivial), exL, go, go, aL_aA b P y hD hτ]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h => funext fun x => (msk_eq b ε hor (d := d) (congrFun hm x).symm).2 (congrFun h x), fun h => by rw [h]⟩
  | (r, .inl e) :: M, t0, γ, hv, hm => by
    have hv : VM b ε hor M (mk (Y := 𝐘) γ) := hv
    have hm : mk (Y := 𝐘) γ' = mrun b ε hor M (mk (Y := 𝐘) γ) := hm
    rw [exL, go, go, aL_aA b P y hD hτ]
    show (if Vet b ε hor ((r, .inl e) :: M) (mk (Y := 𝐘) γ) then _ * rt P g y e.1 * _ else 0) = _ * rt P g y e.1 * (stL b (Sum.inl e : Ac d) γ).elim 0 _
    by_cases h1 : ∀ x : Pl d, tch (Sum.inl e : Ac d) x → mk (Y := 𝐘) γ x = none
    · have sc : ∀ x : Pl d, tch (Sum.inl e : Ac d) x → b.succ (γ x) = true := fun x hx => (msk_n b ε hor (d := d)).1 (h1 x hx)
      by_cases c : ∀ (x : Pl d) p, tu (Sum.inl e : Ac d) x = some p → b.prox (γ x) = p.1
      · set δ : Sl d → b.Λ := fun x => (tu (Sum.inl e : Ac d) (x : Pl d)).elim (γ x) fun p => b.lab p.2 with hδ
        have e1 : stL b (Sum.inl e : Ac d) γ = some δ := by
          unfold stL; exact if_pos fun x p hp => ⟨sc x (by unfold tch; rw [hp]; rfl), c x p hp⟩
        have e2 : stA (Sum.inl e : Ac d) (lp b γ) = some (lp b δ) := by
          unfold stA; rw [if_pos (show ∀ (x : Pl d) p, tu (Sum.inl e : Ac d) x = some p → lp b γ x = p.1 from c)]; congr 1; funext x; unfold lp; rw [hδ]; dsimp only
          cases tu (Sum.inl e : Ac d) x with
          | none => rfl
          | some p => exact (prox_lab b _).symm
        have e3 : mk (Y := 𝐘) δ = mk (Y := 𝐘) γ := by
          funext x; show mask (Y := 𝐘) (δ x) = mask (Y := 𝐘) (γ x); rw [hδ]; dsimp only
          cases hx : tu (Sum.inl e : Ac d) x with
          | none => rfl
          | some p => exact ((msk_n b ε hor (d := d)).2 (succ_lab b _)).trans (h1 x (by unfold tch; rw [hx]; rfl)).symm
        rw [e1, e2]
        show (if _ then _ * _ * go stA (cA P g y) (aA P y) (exL b ε hor M) r (lp b δ) T (lp b γ') else 0) = _ * _ * go (Fst b ε hor) (C2 b ε hor P g y) (aL b P.μ y) M r δ T γ'
        rw [← core hD hτ T γ' M r δ (e3 ▸ hv) (e3 ▸ hm), e3]
        by_cases h2 : Vet b ε hor M (mk (Y := 𝐘) γ)
        · rw [if_pos ⟨h1, h2⟩, if_pos h2]
        · rw [if_neg fun k => h2 k.2, if_neg h2, mul_zero]
      · have e1 : stL b (Sum.inl e : Ac d) γ = none := by unfold stL; exact if_neg fun k => c fun x p hp => (k x p hp).2
        have e2 : stA (Sum.inl e : Ac d) (lp b γ) = none := by unfold stA; exact if_neg fun k => c k
        rw [e1, e2]; simp
    · rw [if_neg fun k => h1 k.1]
      have e1 : stL b (Sum.inl e : Ac d) γ = none := by
        unfold stL; refine if_neg fun k => h1 fun x hx => ?_
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hx
        exact (msk_n b ε hor (d := d)).2 (k x p hp).1
      rw [e1]; simp
  | (s, .inr v) :: M, t0, γ, hv, hm => by
    have hm : mk (Y := 𝐘) γ' = mrun b ε hor M (upd b ε hor v (mk (Y := 𝐘) γ)) := hm
    obtain ⟨hv1, hv⟩ := hv
    set xs : List (Pl d) := (((𝐘).X v.1).toList : List (Pl d)).mergeSort fun x x' => decide (key (s, mkA b ε hor v x) ≤ key (s, mkA b ε hor v x')) with hxs
    have pm : xs.Perm ((𝐘).X v.1).toList := List.mergeSort_perm _ _
    have nd : xs.Nodup := pm.nodup_iff.2 (Finset.nodup_toList _)
    have mem : ∀ x : Pl d, x ∈ xs ↔ x ∈ (𝐘).X v.1 := fun x => by rw [pm.mem_iff]; exact Finset.mem_toList
    have pr : (xs.map fun x => cA P g y (mkA b ε hor v x)).prod = ∏ x ∈ (𝐘).X v.1, cA P g y (mkA b ε hor v x) := by
      rw [(pm.map _).prod_eq]; exact Finset.prod_map_toList _ _
    rw [exL, go_t0 stA _ _ s, go, aL_aA b P y hD hτ]
    show (if Vet b ε hor M (upd b ε hor v (mk (Y := 𝐘) γ)) then _ * go _ _ _ (xs.map (fun x => (s, mkA b ε hor v x)) ++ _) _ _ _ _ else 0) = _ * (∏ x ∈ (𝐘).X v.1, cA P g y (mkA b ε hor v x)) * (stV b ε hor v γ).elim 0 _
    rw [block b ε hor P g y s v T (lp b γ') _ xs nd, pr]
    by_cases c : ∀ x ∈ (𝐘).X v.1, γ x = v.2.1 x
    · set δ : Sl d → b.Λ := fun x => if x ∈ (𝐘).X v.1 then v.2.2 x else γ x with hδ
      have e1 : stV b ε hor v γ = some δ := if_pos c
      have e2 : (fun z : Pl d => if z ∈ xs then b.prox (v.2.2 z) else lp b γ z) = lp b δ := by
        funext z; unfold lp; rw [hδ]; dsimp only
        by_cases k : z ∈ xs
        · rw [if_pos k, if_pos ((mem z).1 k)]
        · rw [if_neg k, if_neg fun q => k ((mem z).2 q)]
      have e3 : mk (Y := 𝐘) δ = upd b ε hor v (mk (Y := 𝐘) γ) := by
        funext x; show mask (Y := 𝐘) (δ x) = if _ then _ else _; rw [hδ]; dsimp only; split_ifs <;> rfl
      rw [e1, if_pos (show ∀ x : Pl d, x ∈ xs → lp b γ x = b.prox (v.2.1 x) from fun x hx => by unfold lp; rw [c x ((mem x).1 hx)]), e2]
      show _ = _ * _ * go (Fst b ε hor) (C2 b ε hor P g y) (aL b P.μ y) M s δ T γ'
      rw [← core hD hτ T γ' M s δ (e3 ▸ hv) (e3 ▸ hm), e3]
      split_ifs
      · ring
      · rw [mul_zero]
    · have e1 : stV b ε hor v γ = none := if_neg c
      rw [e1, if_neg (show ¬ ∀ x : Pl d, x ∈ xs → lp b γ x = b.prox (v.2.1 x) from fun k => c fun x hx => (msk_eq b ε hor (d := d) (hv1 x hx)).2 (k x ((mem x).2 hx)))]
      simp
end
end FH.PD
#print axioms FH.PD.core
