/-
FH.W16_Pt. One term of the word expansion = the term of the path expansion with the same vertices, ordinary events and labels at time 0 (`WT_pt`). No axioms, no `sorry`.
-/
import FH.W16_His
import FH.W16_Traj
import FH.W18_Lists
open MeasureTheory FH.AR FH.HI FH.PA FH.PB FH.PD FH.PE FH.C86Z FH.C86Z.Physical FH.W13
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical
section
variable {X T E : Type} [Fintype X] [Fintype T] [Fintype E]
lemma lin_zero : linear (0 : Coord T X E → ℂ) = 0 := by have := linear_add (0 : Coord T X E → ℂ) 0; simpa using this
lemma ev_zero (a : ℂ) : (eventJ a (0 : E → ℂ) 0 : Jet (Coord T X E)) = Jet.base a := by
  have : (eventOnly (0 : E → ℂ) : Coord T X E → ℂ) = 0 := by funext i; cases i <;> rfl
  unfold eventJ; rw [this, lin_zero]; simp
lemma inc_ext {It : Type} {l l' : List (ℝ × It)} (h : Inc l) (h' : Inc l') (m : ∀ p, p ∈ l ↔ p ∈ l') : l = l' := by
  have nd : ∀ {l : List (ℝ × It)}, Inc l → l.Nodup := fun h => h.imp fun {a c} k e => by rw [e] at k; exact lt_irrefl _ k
  exact inc_eq ((List.perm_ext_iff_of_nodup (nd h) (nd h')).2 m) h h'
lemma lw_inc {A : Type} {w : Wd A} (h : StrictMono w.2) : Inc (lw w) := List.pairwise_ofFn.2 fun _ _ k => h k
end
section model
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (u : T → ℝ)
local notation "𝐘" => Ysy b ε hor d
/-- configuration of a word of vertices and labels at time 0 -/
def cfg' (v : Wd (𝐘).V) (α : Sl d → b.Λ) : (𝐘).Ω := ⟨⟨v.1.1, v.1.2, mk (Y := 𝐘) α⟩, v.2⟩
/-- probed factor of the ordinary letters -/
def hJ (p : ℝ × Ac d) : Jet (Coord T (Pl d) E) := eventJ 1 (match p.2 with | .inl a => ρ p.1 (.inl a) | .inr _ => 0) 0
/-- probed factor of a history -/
def wholeH (ω : Hs d) : Jet (Coord T (Pl d) E) := pathJ 1 (fun t x => ((vl ω x (u t)).n : ℝ)) (fun _ => 1) (fun i : Fin ω.1.1 => match ω.1.2.2 i with
      | .inl a => ρ (ω.2 i) (.inl a)
      | .inr _ => 0) 0
lemma wholeH_eq (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (γ : HB d J) : Interface.wholeJ d J (Readout.sample u hu) ρ γ = wholeH d ρ u γ.1 := rfl
theorem wholeH_list (α : KT d) (l : List (ℝ × Ac d)) : wholeH d ρ u (mkH α l) =
    FH.C86Z.weight (exposure fun t x => (((vl (mkH α l) x (u t)).n : ℝ) : ℂ)) 0 * (l.map (hJ d ρ)).prod := by
  unfold wholeH pathJ
  have : (l.map (hJ d ρ)).prod = (∏ i : Fin l.length, hJ d ρ (l.get i) : Jet (Coord T (Pl d) E)) := by
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [this]; exact one_mul _
lemma prod_ex : ∀ L : List (ℝ × Itm b ε hor d), ((exL b ε hor L).map (hJ d ρ)).prod * ((vs b ε hor d L).map fun p => eventJ (w0W b ε hor d (.inr p.2)) (τ p.1 p.2) 0).prod =
    ((L.map fun p => eventJ (w0W b ε hor d p.2) (slW b ε hor d ρ τ p.1 p.2) 0).prod : Jet (Coord T (Pl d) E))
  | [] => one_mul _
  | (s, .inl e) :: L => by
    rw [vs_l, List.map_cons, List.prod_cons, ← prod_ex L]
    show (((s, (Sum.inl e : Ac d)) :: exL b ε hor L).map (hJ d ρ)).prod * _ = _
    rw [List.map_cons, List.prod_cons, mul_assoc]; rfl
  | (s, .inr v) :: L => by
    rw [vs_r, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← prod_ex L]
    show ((mb b ε hor v s ++ exL b ε hor L).map (hJ d ρ)).prod * _ = _
    have o : ((mb b ε hor v s).map (hJ d ρ)).prod = (1 : Jet (Coord T (Pl d) E)) := by
      refine List.prod_eq_one fun z hz => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      obtain ⟨x, _, rfl⟩ := (mem_mb b ε hor).1 ha
      exact ev_zero 1
    rw [List.map_append, List.prod_append, o, one_mul]
    exact mul_left_comm _ _ _
/-- **the two terms agree** -/
theorem WT_pt (hD : D.Good) (hτ : P.τ = D.τ) (hn : NoPin b ε hor d τ) {L : Wd (Itm b ε hor d)} (hL : L.2 ∈ Simp L.1.1 J) {e : Wd (EvT d)} {v : Wd (𝐘).V}
    (hv : v.2 ∈ Simp v.1.1 J) (m1 : ∀ t a, (t, Sum.inl a) ∈ lw L ↔ (t, a) ∈ lw e) (m2 : ∀ t a, (t, Sum.inr a) ∈ lw L ↔ (t, a) ∈ lw v)
    (hg : Gd' b ε hor d J (cfg' b ε hor d v (fun _ => b.lab .e)) e) (α : Sl d → b.Λ) (s) :
    WT b ε P hor d J ρ τ u α L s = if Valid true (cfg' b ε hor d v α) then swF b ε P hor d J (turn 1) (cfg' b ε hor d v α) *
      ((gw b ε P hor d J 0 (cfg' b ε hor d v α) α e : ℂ) * (wholeH d ρ u (mkH (lp b α) (exL b ε hor (Mw b ε hor d (cfg' b ε hor d v α) e))) * W18.pcJ b ε hor d τ u (cfg' b ε hor d v α)) s) else 0 := by
  set θ := cfg' b ε hor d v α with hθ
  have hg : Gd' b ε hor d J θ e := hg
  have hv' : θ.2 ∈ Simp θ.1.1 J := hv
  have iL : Inc (lw L) := lw_inc hL.2
  have M : Mw b ε hor d θ e = lw L := by
    refine inc_ext (Mt_inc b ε hor d J e.1.2 hv' hg.1 hg.2) iL fun p => ?_
    refine (Mt_mem b ε hor d e.1.2 p).trans ?_
    obtain ⟨t, z⟩ := p
    cases z with
    | inl a =>
      rw [m1]; unfold lw; rw [List.mem_ofFn]
      constructor
      · rintro (⟨i, h⟩ | ⟨k, h⟩)
        · simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact ⟨i, Prod.ext h.1.symm h.2.symm⟩
        · simp at h
      · rintro ⟨i, h⟩; rw [Prod.mk.injEq] at h; exact .inl ⟨i, by rw [← h.1, ← h.2]⟩
    | inr a =>
      rw [m2]; unfold lw; rw [List.mem_ofFn]
      constructor
      · rintro (⟨i, h⟩ | ⟨k, h⟩)
        · simp at h
        · simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact ⟨k, Prod.ext h.1.symm h.2.symm⟩
      · rintro ⟨i, h⟩; rw [Prod.mk.injEq] at h; exact .inr ⟨i, by rw [← h.1, ← h.2]; rfl⟩
  have V : vs b ε hor d (lw L) = cf θ := by
    refine inc_ext ?_ (lw_inc (w := v) hv.2) fun p => ?_
    · unfold vs; rw [Inc, List.pairwise_filterMap]
      refine iL.imp fun {a c} h x hx y hy => ?_
      cases ha : a.2 with
      | inl _ => rw [ha] at hx; cases hx
      | inr _ => cases hc : c.2 with
        | inl _ => rw [hc] at hy; cases hy
        | inr _ => rw [ha] at hx; rw [hc] at hy; rw [← Option.some.inj hx, ← Option.some.inj hy]; exact h
    · obtain ⟨t, w⟩ := p
      refine Iff.trans ?_ (m2 t w)
      unfold vs; rw [List.mem_filterMap]
      constructor
      · rintro ⟨⟨r, z⟩, hz, o⟩
        cases z with
        | inl _ => cases o
        | inr z =>
          have o : some (r, z) = some (t, w) := o
          rw [← (Prod.mk_inj.1 (Option.some.inj o)).1, ← (Prod.mk_inj.1 (Option.some.inj o)).2]; exact hz
      · exact fun h => ⟨_, h, rfl⟩
  have run : WT b ε P hor d J ρ τ u α L s = gz (Fst b ε hor) (mW b ε P hor d) (diW b ε P hor d) (lw L) 0 α J α *
      prJ (w0W b ε hor d) (slW b ε hor d ρ τ) (nuW b d) u (lw L) (tra (Fst b ε hor) (lw L) α) s := by
    have hM : ∀ (x : Itm b ε hor d) (γ α : Sl d → b.Λ), matW b ε P hor d x γ α = @ite ℂ (Fst b ε hor x α = some γ) (Classical.propDecidable _) (mW b ε P hor d x α) 0 := fun x γ α => by
      rw [matW_run b ε P hor d hD x γ α]; split_ifs <;> rfl
    have h := sum_run (F := Fst b ε hor) (m := mW b ε P hor d) (M := matW b ε P hor d) (diW b ε P hor d) (fun x γ α => by convert hM x γ α) α (J:ℝ) L.1.1 L.1.2 L.2 0 α (fun w => prJ (w0W b ε hor d) (slW b ε hor d ρ τ) (nuW b d) u (lw L) w s) hL.2
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun γ _ => ?_
    have q : wordF (J:ℝ) (diW b ε P hor d) (matW b ε P hor d) (w0W b ε hor d) (slW b ε hor d ρ τ) (nuW b d) u L.1.2 L.2 γ s =
        wmg (diW b ε P hor d) 0 (J:ℝ) (matW b ε P hor d) L.1.2 L.2 γ * prJ (w0W b ε hor d) (slW b ε hor d ρ τ) (nuW b d) u (lw L) (fun t => γ (cnt L.2 t)) s := by
      unfold wordF prJ lw; rw [Jet.base_mul, List.map_ofFn, List.prod_ofFn]; rfl
    rw [q]
    by_cases k : γ 0 = α ∧ γ (Fin.last L.1.1) = α
    · rw [if_pos k, if_pos k]
    · rw [if_neg k, if_neg k]
  rw [run, gz_go, V]
  have gwe : gw b ε P hor d J 0 θ α e = gR b ε hor d 0 θ * go (Fst b ε hor) (Cst b ε hor P 0 FHG.Fld.zero) (aL b P.μ FHG.Fld.zero) (lw L) 0 α J α := by unfold gw; rw [M]
  rw [gwe, M]
  by_cases g0 : go (Fst b ε hor) (Cst b ε hor P 0 FHG.Fld.zero) (aL b P.μ FHG.Fld.zero) (lw L) 0 α J α = 0
  · rw [g0]; simp
  obtain ⟨ok, fe⟩ := go_ok _ _ _ _ _ _ _ g0
  have vl' := ok_VL b ε hor d _ _ ok
  rw [fe, V] at vl'
  by_cases of : ∀ a ∈ cf θ, Off (Y := 𝐘) a.2
  swap
  · push_neg at of
    rw [rv_off b ε P hor d J _ _ _ of, if_neg]
    · simp
    · intro q; obtain ⟨a, ha, na⟩ := of; exact na (((val_iff hv'.2).1 q).off a ha)
  have vd : Valid true θ := (val_iff hv'.2).2 ⟨of, vl'.1, fun x l h => by
    have h : mask (Y := 𝐘) (α x) = some l := h
    unfold mask at h; split_ifs at h with c
    rw [← Option.some.inj h]; simpa using c, vl'.2⟩
  rw [if_pos vd, show mk (Y := 𝐘) α = θ.1.2.2 from rfl, rv_sw b ε P hor d J hτ vd hv']
  have key : prJ (w0W b ε hor d) (slW b ε hor d ρ τ) (nuW b d) u (lw L) (tra (Fst b ε hor) (lw L) α) = Jet.base (gR b ε hor d 0 θ : ℂ) * (wholeH d ρ u (mkH (lp b α) (exL b ε hor (lw L))) * W18.pcJ b ε hor d τ u θ) := by
    unfold prJ; rw [← prod_ex, V]
    have c1 : ((cf θ).map fun p => eventJ (w0W b ε hor d (.inr p.2)) (τ p.1 p.2) 0).prod = Jet.base (gR b ε hor d 0 θ : ℂ) * (vertJ b ε hor d τ θ : Jet (Coord T (Pl d) E)) := by
      unfold cf vertJ gR; rw [List.map_ofFn, List.prod_ofFn, Complex.ofReal_prod, W18.base_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      show eventJ (w0W b ε hor d (.inr (θ.1.2.1 k))) (τ (θ.2 k) (θ.1.2.1 k)) 0 = _
      by_cases c : Lt.src (θ.1.2.1 k).1 = 0
      · rw [if_pos c, Complex.ofReal_one]
        have : w0W b ε hor d (.inr (θ.1.2.1 k)) = factor b ε hor d 0 (θ.1.2.1 k) := by
          show (if _ ∨ _ then (0:ℂ) else 1) = if _ then _ else _
          simp [c]
        rw [this]; exact (one_mul _).symm
      · rw [if_neg c, show τ (θ.2 k) (θ.1.2.1 k) = 0 from funext fun i => hn _ _ i c, ev_zero]
        have : w0W b ε hor d (.inr (θ.1.2.1 k)) = 0 := if_pos (.inr c)
        have z : (Jet.base 0 : Jet (Coord T (Pl d) E)) = 0 := map_zero (Jet.scalar : ℂ →+* _)
        rw [this, Complex.ofReal_zero, z, zero_mul]
    have c2 : (exposure (fun t x => ((nuW b d x (tra (Fst b ε hor) (lw L) α (u t)) : ℝ) : ℂ)) : Coord T (Pl d) E → ℂ) =
        exposure (fun t x => (((vl (mkH (lp b α) (exL b ε hor (lw L))) x (u t)).n : ℝ) : ℂ)) + exposure (fun t x => ((C86B.failedQ b ε hor θ x (u t) : ℝ) : ℂ)) := by
      rw [← W18.expo_add]; congr 1; funext t x
      rw [nu_tra b ε hor d hD iL ok hv'.2 V.symm rfl x (u t)]; push_cast; rfl
    rw [c1, c2, FH.C86Z.weight_add, wholeH_list]; unfold W18.pcJ; ring
  rw [key, Jet.base_mul]; push_cast; ring
end model
end FH.W16
#print axioms FH.W16.WT_pt
