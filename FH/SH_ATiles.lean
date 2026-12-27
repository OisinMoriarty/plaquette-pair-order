/-
  Count the actions on each face at its own level. Inherited faces
  use only the top tile and standard faces use elementary tiles.
-/
import FH.SH_AGroups
import FH.T8_Pot
import FH.SH_AOp
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P : Params} {c : DConst} {Pal : Palette} {T : Tile}
    {Q W : Box} {lam r : Record} {a R δ M : ℝ} {i : ℕ}
    {I : Finset Face} {u : Face → ℝ} {f : Face}

def indic (f : Face) (a : Action) : ℕ := if a.f = f then 1 else 0

theorem indic_tile (Q : Box) (lam : Record) (T : Tile) (f : Face) :
    onSum Q lam (indic f) T = if T.f = f then KP Q lam T else 0 := by
  classical
  have h : (onTile Q lam T).map (indic f) =
      (onTile Q lam T).map (fun _ => if T.f = f then 1 else 0) := by
    refine List.map_congr_left fun b hb => ?_
    have he : b.f = T.f := (of_decide_eq_true (List.mem_filter.1 hb).2).1
    rw [indic,he]
  rw [onSum,h]
  split <;> simp [KP]

theorem face_count (hq : Q.OnLattice) (hf : FeetOn Q lam) (f : Face) (j : ℕ)
    (h : ∀ T ∈ tilesAt j, T.f = f → (KP Q lam T : ℝ) ≤ T.width Q ^ 2 / 100) :
    (((lam.acts.map (indic f)).sum : ℕ) : ℝ) ≤ Q.s ^ 2 / 100 := by
  rw [← onSum_level hq lam hf _ j,sum_tilesAt]
  simp only [indic_tile]
  rw [sum_eq_single_of_mem f (mem_univ _)]
  · simp only [if_true,Nat.cast_sum]
    calc
      _ ≤ ∑ _k ∈ range (2 ^ j) ×ˢ range (2 ^ j), (Q.s / 2 ^ j)^2 / 100 := by
        refine sum_le_sum fun k hk => h _ ?_ rfl
        obtain ⟨h1,h2⟩ := mem_product.1 hk
        exact mem_tilesAt_D.2 ⟨rfl,mem_range.1 h1,mem_range.1 h2⟩
      _ = _ := by
        rw [sum_const, card_product,card_range,nsmul_eq_mul]
        push_cast
        field_simp
  · intro f' _ hn
    simp [hn]

theorem full_count (hq : Q.OnLattice) (hf : FeetOn Q lam)
    (h : ∀ f : Face, ∃ j, ∀ T ∈ tilesAt j, T.f = f → (KP Q lam T : ℝ) ≤ T.width Q ^ 2 / 100) :
    (lam.acts.length : ℝ) ≤ 6 * Q.s ^ 2 / 100 := by
  have hh : ∀ f : Face, (((lam.acts.map (indic f)).sum : ℕ) : ℝ) ≤ Q.s ^ 2 / 100 := fun f => by
    obtain ⟨j,hj⟩ := h f
    exact face_count hq hf f j hj
  have he : (fun b => ∑ f : Face, indic f b) = (fun _ : Action => (1:ℕ)) := by
    funext b
    simp [indic]
  have hc : Fintype.card Face = 6 := by decide
  have hs := sum_le_sum fun f (_ : f ∈ (univ : Finset Face)) => hh f
  rw [← Nat.cast_sum, ← sum_list_comm, he, sum_const, card_univ, hc, nsmul_eq_mul] at hs
  simp at hs
  linarith only [hs]

theorem port_count (P : Params) (hf : T.f.temporal = false) (h : StdLateral Pal Q lam T) :
    (KP Q lam T : ℝ) ≤ |flux P Q lam T| + 2 := by
  obtain ⟨F,π,s,hg⟩ := h.1
  have hd : sumDn (onTile Q lam T) = -F := by
    have := (hg.map dnL).sum_eq.trans (port_dn F π s)
    rw [List.map_map] at this
    exact this
  have hc : KP Q lam T = (portLetters F π s).length := by
    simpa [KP] using hg.length_eq
  have hw : (portLetters F π s).length ≤ F.natAbs + 2 := by
    cases π <;> cases s <;> simp [portLetters]
  rw [hc,flux_lat _ _ _ hf,hd,Int.cast_neg,neg_neg]
  exact (Nat.cast_le.mpr hw).trans (by rw [Nat.cast_add,Int.cast_natAbs,Int.cast_abs]; norm_num)

theorem empty_tem (hf : T.f.temporal = true) (hw : WellFormed W r)
    (hh : ∀ b ∈ r.acts, b.kind = .half) : onTile W r T = [] := by
  classical
  refine List.filter_eq_nil_iff.2 fun a ha h => ?_
  have e : a.f = T.f := (of_decide_eq_true h).1
  have := ((hw a ha).2.2.2.1 (hh a ha)).1
  rw [e,hf] at this
  contradiction

#print axioms full_count
#print axioms port_count
end FH.QG.SH.A
