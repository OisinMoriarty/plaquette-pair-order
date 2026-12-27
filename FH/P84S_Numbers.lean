/-
Endpoint statistics and increments under wall correspondence.
Pairing uses the actual site bijection and the time orientation.
-/
import FH.P84S_Walls
open scoped ENNReal
noncomputable section
namespace FH.P84S

lemma Sign.difference (σ : Sign) (x y : ℝ) :
    |σ.real x - σ.real y| = |x-y| := by
  cases σ with
  | keep => rfl
  | turn c => simp only [Sign.real]; rw [sub_sub_sub_cancel_left,abs_sub_comm]

lemma Sign.dx (σ : Sign) (x y : ℤ) :
    (σ.idx 0 x - σ.idx 0 y).natAbs = (x-y).natAbs := by
  cases σ <;> simp only [Sign.idx]; omega

namespace Motion
variable (m : Motion) {Q : Box} {S S' : Finset Site} {w w' : Word}
    {l l' : List Action}

lemma site_adj (x y : Site) : adjacent (m.site x) (m.site y) ↔ adjacent x y := by
  simp only [adjacent,site,Sign.dx]

lemma site_sum {α : Type} [AddCommMonoid α] {g g' : Site → α}
    (hs : ∀ z, m.site z ∈ S' ↔ z ∈ S) (hg : ∀ z, g' (m.site z) = g z) :
    ∑ z ∈ S', g' z = ∑ z ∈ S, g z := by
  symm
  exact Finset.sum_bij' (fun z _ => m.site z) (fun z _ => m.site z)
    (fun z h => (hs z).mpr h)
    (fun z h => (hs _).mp (by rw [site_site]; exact h))
    (fun z _ => m.site_site z) (fun z _ => m.site_site z) (fun z _ => (hg z).symm)

theorem site_card (hs : ∀ z, m.site z ∈ S' ↔ z ∈ S) : S'.card = S.card := by
  simpa using m.site_sum (g:=fun _ => (1:ℕ)) (g':=fun _ => (1:ℕ)) hs (fun _ => rfl)
theorem site_count (hs : ∀ z, m.site z ∈ S' ↔ z ∈ S) (hw : ∀ z, w' (m.site z) = w z) :
    count S' w' = count S w :=
  m.site_sum hs (fun z => congrArg Letter.n (hw z))
theorem site_parity (hs : ∀ z, m.site z ∈ S' ↔ z ∈ S) (hw : ∀ z, w' (m.site z) = w z) :
    parity S' w' = parity S w :=
  m.site_sum hs (fun z => congrArg Letter.par (hw z))

theorem mobile_map (hs : ∀ z, m.site z ∈ S' ↔ z ∈ S) (hw : ∀ z, w' (m.site z) = w z)
    (h : Mobile S w) : Mobile S' w' := by
  rcases h with ⟨x,hx,hb⟩ | ⟨x,hx,y,hy,ha,hb,e⟩
  · exact Or.inl ⟨_,(hs x).mpr hx,by rwa [hw]⟩
  · exact Or.inr ⟨_,(hs x).mpr hx,_,(hs y).mpr hy,(m.site_adj x y).mpr ha,
        by rwa [hw],by rw [hw,hw,e]⟩
theorem site_mobile (hs : ∀ z, m.site z ∈ S' ↔ z ∈ S) (hw : ∀ z, w' (m.site z) = w z) :
    Mobile S' w' ↔ Mobile S w :=
  ⟨m.mobile_map (fun z => by rw [← hs,site_site]) (fun z => by rw [← hw,site_site]),
   m.mobile_map hs hw⟩

theorem increment (h : l'.Perm (l.map m.action)) : sumDn l' = m.sign (sumDn l) := by
  unfold sumDn
  rw [(h.map _).sum_eq,List.map_map]
  cases e : m.t.rev <;> simp [Function.comp_def,action_dn,sign,e]
  clear h
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,add_comm]

theorem increment_par (h : l'.Perm (l.map m.action)) :
    (l'.map fun a => a.u.dpar).sum =
    if m.t.rev then -(l.map fun a => a.u.dpar).sum else (l.map fun a => a.u.dpar).sum := by
  rw [(h.map _).sum_eq,List.map_map]
  cases e : m.t.rev <;> simp [Function.comp_def,action_dpar,e]

namespace Walls
variable {m} {r r' : Record} (h : m.Walls r r')
include h

lemma lo (z : Site) :
    r'.wlo (m.site z) = (if m.t.rev then r.whi else r.wlo) z := by
  have := congrArg Prod.fst (h.words z)
  cases e : m.t.rev <;> simpa [pair,e] using this
lemma hi (z : Site) :
    r'.whi (m.site z) = (if m.t.rev then r.wlo else r.whi) z := by
  have := congrArg Prod.snd (h.words z)
  cases e : m.t.rev <;> simpa [pair,e] using this

theorem net (Q : Box) : netCount (m.box Q) r' = m.sign (netCount Q r) := by
  unfold netCount
  rw [m.site_count (m.sites Q) h.hi,m.site_count (m.sites Q) h.lo,m.increment h.actions]
  cases e : m.t.rev <;> simp [sign,e]; ring

theorem net_par (Q : Box) :
    netParity (m.box Q) r' = if m.t.rev then -netParity Q r else netParity Q r := by
  unfold netParity
  rw [m.site_parity (m.sites Q) h.hi,m.site_parity (m.sites Q) h.lo,m.increment_par h.actions]
  cases m.t.rev <;> simp only [Bool.false_eq_true,if_false,if_true]; ring

variable {P : Params} {H : ℝ≥0∞} {T : Tile}

theorem kp (ha : Admitted P H Q r) (ht : T ∈ allTiles P.B Q) :
    KP (m.box Q) r' (m.tile T) = KP Q r T :=
  (h.on_tile ha ht).length_eq.trans (List.length_map _)

theorem flux_eq (ha : Admitted P H Q r) (ht : T ∈ allTiles P.B Q) :
    flux P (m.box Q) r' (m.tile T) =
    if m.t.rev then -flux P Q r T else flux P Q r T := by
  have he := m.increment (h.on_tile ha ht)
  unfold flux
  simp only [he]
  by_cases hf : T.f.temporal = true
  · have hs := m.temp_sites ht hf
    have el := m.site_count hs h.lo
    have eh := m.site_count hs h.hi
    have ec := m.site_card hs
    simp only [NP,el,eh,ec]
    cases ef : T.f <;> simp only [ef,Face.temporal] at hf <;> try contradiction
    all_goals cases e : m.t.rev <;> simp [tile,face,ef,sign,e]; ring
  · cases ef : T.f <;> simp only [ef,Face.temporal] at hf <;> try contradiction
    all_goals first
      | solve | cases ex : m.x.rev <;> cases et : m.t.rev <;> simp [tile,face,ef,ex,et,sign]
      | solve | cases ey : m.y.rev <;> cases et : m.t.rev <;> simp [tile,face,ef,ey,et,sign]

end Walls
end Motion
end FH.P84S
#print axioms FH.P84S.Motion.site_mobile
#print axioms FH.P84S.Motion.increment
#print axioms FH.P84S.Motion.Walls.net
#print axioms FH.P84S.Motion.Walls.net_par
#print axioms FH.P84S.Motion.Walls.kp
#print axioms FH.P84S.Motion.Walls.flux_eq
