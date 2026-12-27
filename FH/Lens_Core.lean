/-
A smaller read for one trial. Only the actual moves and the two one-sided
letters at selected times T are compared. The gluing argument will recover
full agreement in the interior, including prescribed and pin clocks.
-/
import FH.Weak_Loc
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Lens
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

structure Compare (X : Finset (RC d J)) (T : Set ℝ) (ω ω' : HB d J) : Prop where
  act : ∀ x : Pl d, ∀ t : ℝ, 0 < t → t < J → cellR (x,t) ∈ X →
    ∀ a : Ac d, isMv a = true → (∃ u ∈ uo a, u.1 = x) →
      ((t,a) ∈ acs ω.1 ↔ (t,a) ∈ acs ω'.1)
  wd : ∀ x : Pl d, ∀ t : ℝ, 0 < t → t < J → cellR (x,t) ∈ X → t ∈ T →
    vl ω.1 x t = vl ω'.1 x t ∧ vm ω.1 x t = vm ω'.1 x t

theorem Compare.symm (h : Compare X T ω ω') : Compare X T ω' ω :=
  ⟨fun x t a b c f e u => (h.act x t a b c f e u).symm,
   fun x t a b c e => ⟨(h.wd x t a b c e).1.symm,(h.wd x t a b c e).2.symm⟩⟩

theorem Compare.mono {Y : Finset (RC d J)} {U : Set ℝ} (h : Compare X T ω ω')
    (s : Y ⊆ X) (r : U ⊆ T) : Compare Y U ω ω' :=
  ⟨fun x t a b c => h.act x t a b (s c),
    fun x t a b c e => h.wd x t a b (s c) (r e)⟩

def Clear (J : ℕ) (Q : Box) (T : Set ℝ) : Prop :=
  (0 < md J Q.t0 ∧ md J Q.t0 ∈ T) ∧ (0 < md J Q.t1 ∧ md J Q.t1 ∈ T)

structure Interior (Q : Box) (ω ω' : HB d J) : Prop where
  st : ∀ x, seam Q J x → ω.1.1.2.1 x = ω'.1.1.2.1 x
  act : ∀ x s, inS Q x → inT Q J s → 0 < s → s < J →
    ∀ a : Ac d, (tu a x).isSome = true → ((s,a) ∈ acs ω.1 ↔ (s,a) ∈ acs ω'.1)
  wd : ∀ x s, inS Q x → inT Q J s → 0 < s → s < J →
    vl ω.1 x s = vl ω'.1 x s ∧ vm ω.1 x s = vm ω'.1 x s

def Both (Q : Box) (X : Finset (RC d J)) (T : Set ℝ) (ω ω' : HB d J) : Prop :=
  Interior Q ω ω' ∧ Compare X T ω ω'

theorem at_high (J : ℕ) [NeZero J] (Q : Box) :
    |cdf J (md J Q.t1 - (Q.t0 + Q.len/2))| ≤ Q.len/2 := by
  obtain ⟨k,hk⟩ := md_ex (J:=J) Q.t1
  refine (cdf_min (p:=J) dpos _ k).trans (le_of_eq ?_)
  rw [hk,show Q.t1 + J * k - (Q.t0 + Q.len/2) - J * k = Q.len/2 by
    unfold Box.t1; ring, abs_of_pos (by have := Q.hlen; linarith)]

theorem words (hX : cls' (d:=d) (J:=J) Q ⊆ X) (hQ : Clear J Q T) (H : Compare X T ω ω')
    {x : Pl d} (hx : inS Q x) :
    vl ω.1 x (md J Q.t0) = vl ω'.1 x (md J Q.t0) ∧
    vm ω.1 x (mdR J Q.t1) = vm ω'.1 x (mdR J Q.t1) := by
  have l := md_pos (J:=J) Q.t0
  have u := md_pos (J:=J) Q.t1
  rw [mdR_eq hQ.2.1.ne']
  exact ⟨(H.wd x _ hQ.1.1 l.2 (hX (cell_cl l.1 l.2 hx (t0_cl _))) hQ.1.2).1,
     (H.wd x _ hQ.2.1 u.2 (hX (cell_cl u.1 u.2 hx (at_high J Q))) hQ.2.2).2⟩

theorem deep (Q : Box) (x : Pl d) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < J)
    (h : 0 < dep Q (cellR (J:=J) (x,t))) : inS Q x ∧ inT Q J t := by
  obtain ⟨p1,p2,k,p3⟩ := cellR_c (J:=J) x h0 h1
  unfold dep at h
  dsimp only [rlc] at h
  rw [p1,p2] at h
  obtain ⟨a,b⟩ := lt_min_iff.1 (sub_pos.1 h)
  obtain ⟨b,c⟩ := lt_min_iff.1 b
  refine ⟨⟨by linarith only [a], by linarith only [b]⟩, ?_⟩
  let y := (pos (cellR (x,t) : RC d J)).2.2
  have q := cdf_tri (p:=J) dpos (y-(Q.t0+Q.len/2)) (t-y)
  rw [show y-(Q.t0+Q.len/2)+(t-y) = t-(Q.t0+Q.len/2) by ring] at q
  have a := cdf_min (p:=J) dpos (t-y) (-k)
  rw [Int.cast_neg,show t-y-J*(-(k:ℝ)) = -(y-t-J*k) by ring, abs_neg] at a
  unfold inT
  dsimp [y] at a q
  linarith

theorem Interior.read (h : Interior Q ω ω') (hd : ∀ z ∈ X, 0 < dep Q z) : agB X ω ω' := by
  refine ⟨fun x t p q z => ?_,fun x z => h.st _ (deep Q x 0 le_rfl dpos (hd _ z))⟩
  obtain ⟨s,u⟩ := deep Q x t p.le q (hd _ z)
  refine ⟨(h.wd x t s u p q).1,fun a ha => h.act x t s u p q a ?_⟩
  obtain ⟨v,hv,e⟩ := ha
  unfold tu
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨v,hv,decide_eq_true e⟩

end FH.RiskH.Lens
#print axioms FH.RiskH.Lens.Interior.read
