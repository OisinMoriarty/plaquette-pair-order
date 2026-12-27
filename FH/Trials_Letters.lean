/-
A relation between face records in translated charts. No order is required
between different physical actions in a wall list.
-/
import FH.Trials_Move
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Translate
open Classical
open FHG (V3)
variable {Q : Box} {a : Site} {j : ℤ} {l m : Record}
variable {P : Params} {T : Tile} {c : Tol} {H : ℝ≥0∞}

def same (Q : Box) (a : Site) (w v : Word) := ∀ x ∈ Q.sites, v (x+a) = w x

def move (a : Site) (j : ℤ) (A : Action) : Action :=
  ⟨A.t+j,⟨A.u.x+a,A.u.a,A.u.a'⟩,A.f,tag a j A.f A.foot,A.kind⟩

structure Related (Q : Box) (a : Site) (j : ℤ) (l m : Record) : Prop where
  lo : same Q a l.wlo m.wlo
  hi : same Q a l.whi m.whi
  acts : m.acts.Perm (l.acts.map (move a j))

variable {w v : Word} {R : Finset Site}

theorem count_eq (h : same Q a w v) (hs : R ⊆ Q.sites) :
    count (R.image (· + a)) v = count R w := by
  unfold count
  rw [Finset.sum_image (fun x _ y _ he => add_right_cancel he)]
  exact Finset.sum_congr rfl fun x hx => congrArg Letter.n (h x (hs hx))

theorem parity_eq (h : same Q a w v) (hs : R ⊆ Q.sites) :
    parity (R.image (· + a)) v = parity R w := by
  unfold parity
  rw [Finset.sum_image (fun x _ y _ he => add_right_cancel he)]
  exact Finset.sum_congr rfl fun x hx => congrArg Letter.par (h x (hs hx))

theorem mobile_eq (h : same Q a w v) (hs : R ⊆ Q.sites) :
    Mobile (R.image (· + a)) v ↔ Mobile R w := by
  have adj (x y : Site) : adjacent (x+a) (y+a) ↔ adjacent x y := by
    simp [adjacent,add_sub_add_right_eq_sub]
  constructor
  · rintro (⟨x,hx,hb⟩|⟨x,hx,y,hy,h1,h2,h3⟩)
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact .inl ⟨u,hu,by rwa [h u (hs hu)] at hb⟩
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      rw [h u (hs hu)] at h2 h3
      rw [h z (hs hz)] at h3
      exact .inr ⟨u,hu,z,hz,(adj u z).mp h1,h2,h3⟩
  · rintro (⟨x,hx,hb⟩|⟨x,hx,y,hy,h1,h2,h3⟩)
    · exact .inl ⟨_,Finset.mem_image_of_mem (· + a) hx,by rw [h x (hs hx)]; exact hb⟩
    · refine .inr ⟨_,Finset.mem_image_of_mem (· + a) hx,_,Finset.mem_image_of_mem (· + a) hy,
        (adj x y).mpr h1,?_,?_⟩
      · rwa [h x (hs hx)]
      · rwa [h x (hs hx),h y (hs hy)]

theorem np_eq (h : same Q a w v) (ht : T.f.temporal = true) (j : ℤ) :
    NP (shift a j Q) v T = NP Q w T := by
  rw [NP,NP,tile_sites ht]
  exact count_eq h (Finset.filter_subset _ _)

theorem card_eq (ht : T.f.temporal = true) (Q : Box) (a : Site) (j : ℤ) :
    (T.sites (shift a j Q)).card = (T.sites Q).card := by
  rw [tile_sites ht,Finset.card_image_of_injective _ (fun _ _ he => add_right_cancel he)]

theorem dn {u u' : List Action} (h : u'.Perm (u.map (move a j))) : sumDn u' = sumDn u := by
  unfold sumDn
  rw [(h.map _).sum_eq,List.map_map]
  rfl

theorem dn_in {u u' : List Action} (h : u'.Perm (u.map (move a j))) (t : ℝ) :
    sumDn (u'.filter fun A => decide (A.t < t)) =
      sumDn (u.filter fun A => decide (A.t < t-j)) := by
  apply dn (a:=a) (j:=j)
  refine (h.filter _).trans (List.Perm.of_eq ?_)
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun A _ => by simp [move,lt_sub_iff_add_lt]

theorem dn_fin {u u' : List Action} (h : u'.Perm (u.map (move a j))) (t : ℝ) :
    sumDn (u'.filter fun A => decide (t ≤ A.t)) =
      sumDn (u.filter fun A => decide (t-j ≤ A.t)) := by
  apply dn (a:=a) (j:=j)
  refine (h.filter _).trans (List.Perm.of_eq ?_)
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun A _ => by simp [move]

variable (h : Related Q a j l m)
include h

theorem Related.onT (T : Tile) :
    (onTile (shift a j Q) m T).Perm ((onTile Q l T).map (move a j)) := by
  unfold onTile
  refine (h.acts.filter _).trans (List.Perm.of_eq ?_)
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun A _ => ?_
  by_cases hf : A.f = T.f
  · simp only [move,hf,region,Function.comp_apply]
  · simp [move,hf]

theorem Related.caps (T : Tile) :
    (capsOn (shift a j Q) m T).Perm ((capsOn Q l T).map (move a j)) := by
  unfold capsOn
  refine ((h.onT T).filter _).trans (List.Perm.of_eq ?_)
  rw [List.filter_map]
  rfl

theorem Related.net : netCount (shift a j Q) m = netCount Q l := by
  rw [netCount,sites,count_eq h.hi (Finset.Subset.refl _),count_eq h.lo (Finset.Subset.refl _),dn h.acts]
  rfl

theorem Related.par : netParity (shift a j Q) m = netParity Q l := by
  rw [netParity,sites,parity_eq h.hi (Finset.Subset.refl _),parity_eq h.lo (Finset.Subset.refl _),
    (h.acts.map _).sum_eq,List.map_map]
  rfl

theorem Related.kp (T : Tile) : KP (shift a j Q) m T = KP Q l T := by
  rw [KP,(h.onT T).length_eq,List.length_map]
  rfl

end FH.RiskH.Translate
#print axioms FH.RiskH.Translate.Related.onT
#print axioms FH.RiskH.Translate.Related.net

