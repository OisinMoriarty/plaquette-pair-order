/-
Involutions of the actual torus action space. Reflecting a positive
bond in its own direction re-anchors at the old head. Reversing time
swaps the two labels at each site and negates a prescribed source.
-/
import FH.P84S_Motion
import FH.R4_Refl5
import FH.Sanity
open FH.PA FH.PB FHG
noncomputable section
namespace FH.P84S

variable {d : ℕ} [NeZero d]

def lift (p : Pl d) : Site := ((p.1 : ℕ), (p.2 : ℕ))
@[simp] theorem lift_tp (p : Site) : lift (tp d p) = redT d p := by
  have h : (d:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp only [lift,tp,redT,Int.toNat_of_nonneg (Int.emod_nonneg _ h)]
@[simp] theorem tp_lift (p : Pl d) : tp d (lift p) = p := by
  change (tj d (p.1 : ℕ), tj d (p.2 : ℕ)) = p
  simp
@[simp] theorem tp_red (p : Site) : tp d (redT d p) = tp d p := by
  rw [← lift_tp, tp_lift]
theorem tp_eq_red {p q : Site} : tp d p = tp d q ↔ redT d p = redT d q := by
  constructor
  · intro h; rw [← lift_tp, ← lift_tp, h]
  · intro h; rw [← tp_red (d:=d) p, ← tp_red (d:=d) q, h]

namespace Motion
variable (m : Motion)

def back (b : Bool) : Bool := if b then m.x.rev else m.y.rev

lemma nbr_forward (x : Site) {b : Bool} (h : m.back b = false) :
    nbr (m.site x) b = m.site (nbr x b) := by
  cases b
  · cases e : m.y <;> simp [back,e,Sign.rev] at h; simp [site,nbr,e,Sign.idx]
  · cases e : m.x <;> simp [back,e,Sign.rev] at h; simp [site,nbr,e,Sign.idx]
lemma nbr_back (x : Site) {b : Bool} (h : m.back b = true) :
    nbr (m.site (nbr x b)) b = m.site x := by
  cases b
  · cases e : m.y <;> simp [back,e,Sign.rev] at h; simp [site,nbr,e,Sign.idx]; omega
  · cases e : m.x <;> simp [back,e,Sign.rev] at h; simp [site,nbr,e,Sign.idx]; omega

theorem red_congr {x y : Site} (h : redT d x = redT d y) :
    redT d (m.site x) = redT d (m.site y) := by
  rw [← tp_eq_red, ← m.pl_tp, ← m.pl_tp, tp_eq_red.mpr h]

def pair (p : Letter × Letter) : Letter × Letter :=
  if m.t.rev then (p.2,p.1) else p

def sign (s : ℤ) := if m.t.rev then -s else s
def unit (u : Pl d × Letter × Letter) : Pl d × Letter × Letter := (m.pl u.1,m.pair u.2)
@[simp] theorem pair_pair (p : Letter × Letter) : m.pair (m.pair p) = p := by
  cases h : m.t.rev <;> simp [pair,h]
@[simp] theorem sign_sign (s : ℤ) : m.sign (m.sign s) = s := by
  cases h : m.t.rev <;> simp [sign,h]
@[simp] theorem unit_unit (u : Pl d × Letter × Letter) : m.unit (m.unit u) = u := by
  simp [unit]
@[simp] theorem sign_zero : m.sign 0 = 0 := by simp [sign]
theorem sign_ne (s : ℤ) : m.sign s ≠ 0 ↔ s ≠ 0 := by
  cases h : m.t.rev <;> simp [sign,h]

def free (d : ℕ) : FreeEvent → FreeEvent
  | .move x b a u a' u' =>
      let p := m.pair (a,a')
      let q := m.pair (u,u')
      if m.back b then .move (redT d (m.site (nbr x b))) b q.1 p.1 q.2 p.2
      else .move (redT d (m.site x)) b p.1 q.1 p.2 q.2
  | .pin x a a' =>
      let p := m.pair (a,a')
      .pin (redT d (m.site x)) p.1 p.2

theorem pair_move (a u a' u' : Letter) :
    ordMove (m.pair (a,a')).1 (m.pair (u,u')).1 (m.pair (a,a')).2 (m.pair (u,u')).2 =
    ordMove a u a' u' := by
  cases h : m.t.rev <;> simp only [pair,h,if_true,Bool.false_eq_true,if_false]
  exact ordMove_symm _ _ _ _
theorem pair_pin (a a' : Letter) :
    pinMove (m.pair (a,a')).1 (m.pair (a,a')).2 = pinMove a a' := by
  cases h : m.t.rev <;> simp only [pair,h,if_true,Bool.false_eq_true,if_false]
  cases a <;> cases a' <;> rfl

theorem free_ok {e : FreeEvent} (h : okT d e) : okT d (m.free d e) := by
  cases e with
  | move x b a u a' u' =>
    cases hb : m.back b <;> simp only [free,hb,Bool.false_eq_true,if_false,if_true,okT]
    · exact ⟨R4.red_bx (NeZero.pos _) _,by rw [pair_move]; exact h.2⟩
    · exact ⟨R4.red_bx (NeZero.pos _) _,by rw [pair_move,R4.om]; exact h.2⟩
  | pin x a a' =>
    simp only [free,okT]
    exact ⟨R4.red_bx (NeZero.pos _) _,by rw [pair_pin]; exact h.2⟩

lemma red_twice (x : Site) :
    redT d (m.site (redT d (m.site x))) = redT d x := by
  rw [m.red_congr (R4.red_red _),m.site_site]

omit [NeZero d] in
lemma red_back {b : Bool} (h : m.back b = true) (x : Site) :
    redT d (nbr (redT d (m.site (nbr x b))) b) = redT d (m.site x) := by
  rw [R4.red_nbr (R4.red_red _) b,m.nbr_back _ h]

theorem free_twice {e : FreeEvent} (h : okT d e) : m.free d (m.free d e) = e := by
  cases e with
  | move x b a u a' u' =>
    cases hb : m.back b <;> simp only [free,hb,Bool.false_eq_true,if_false,if_true,Prod.mk.eta,pair_pair]
    · rw [m.red_twice, R4.bx_red h.1]
    · rw [m.red_congr (m.red_back hb x),m.site_site,R4.bx_red h.1]
  | pin x a a' =>
    simp only [free,Prod.mk.eta,pair_pair,m.red_twice,R4.bx_red h.1]

def ev (e : EvT d) : EvT d :=
  ⟨m.free d e.1,evo_mem.mpr (m.free_ok (evo_mem.mp e.2))⟩
@[simp] theorem ev_ev (e : EvT d) : m.ev (m.ev e) = e :=
  Subtype.ext (m.free_twice (evo_mem.mp e.2))

def evE (d : ℕ) [NeZero d] : Equiv.Perm (EvT d) := ⟨m.ev,m.ev,m.ev_ev,m.ev_ev⟩

def ac : Ac d → Ac d
  | .inl e => .inl (m.ev e)
  | .inr (l,s,b) => .inr (l.map m.unit, s.map m.sign,b)

@[simp] theorem ac_ac (a : Ac d) : m.ac (m.ac a) = a := by
  rcases a with e | ⟨l,_|s,b⟩ <;> simp [ac,List.map_map,Function.comp_def]

theorem ac_gd {a : Ac d} (h : gd a) : gd (m.ac a) := by
  rcases a with e | p
  · trivial
  · obtain ⟨x,b,c₁,s,rfl⟩ := h
    refine ⟨m.pl x,(m.pair (b,c₁)).1,(m.pair (b,c₁)).2,m.sign s,?_⟩
    simp [unit,sign_ne]

@[simp] theorem ac_isMk (a : Ac d) : isMk (m.ac a) = isMk a := by
  rcases a with e | ⟨l,_|s,b⟩ <;> rfl
@[simp] theorem ac_isPn (a : Ac d) : isPn (m.ac a) = isPn a := by
  rcases a with ⟨e,h⟩ | ⟨l,_|s,b⟩
  · cases e <;> simp only [ac,ev,free,isPn] <;> first | rfl | split_ifs <;> rfl
  · rfl
  · rfl
@[simp] theorem ac_am (P : Params) (g : ℝ) (a : Ac d) :
    am P g (m.ac a) = am P g a := by
  rcases a with ⟨e,h⟩ | ⟨l,_|s,b⟩
  · cases e <;> simp only [ac,ev,free,am] <;> first | rfl | split_ifs <;> rfl
  · rfl
  · simp only [ac,am,Option.map_some,Option.getD_some]
    exact if_congr (m.sign_ne s) rfl rfl

/-- Spatial re-anchoring may reverse the order but preserves every unit. -/
theorem uo_perm (a : Ac d) : (uo (m.ac a)).Perm ((uo a).map m.unit) := by
  rcases a with ⟨e,h⟩ | ⟨l,s,b⟩
  · cases e with
    | pin x a a' =>
      simp only [ac,ev,free,uo,FreeEvent.units,List.map_cons,List.map_nil,unit,Prod.mk.eta,
        m.pl_tp,tp_red]
      exact List.Perm.refl _
    | move x b a u a' u' =>
      cases hb : m.back b
      · have e : tp d (nbr (redT d (m.site x)) b) = tp d (m.site (nbr x b)) := by
          rw [tp_eq_red, R4.red_nbr (R4.red_red _) b,m.nbr_forward _ hb]
        simp only [ac,ev,free,hb,Bool.false_eq_true,if_false,uo,FreeEvent.units,List.map_cons,
          List.map_nil,unit,Prod.mk.eta,m.pl_tp,e,tp_red]
        exact List.Perm.refl _
      · have e := tp_eq_red.mpr (m.red_back (d:=d) hb x)
        simp only [ac,ev,free,hb,if_true,uo,FreeEvent.units,List.map_cons,List.map_nil,unit,
          Prod.mk.eta,m.pl_tp,e,tp_red]
        exact List.Perm.swap _ _ _
  · exact List.Perm.refl _

theorem mem_uo {a : Ac d} {u : Pl d × Letter × Letter} :
    m.unit u ∈ uo (m.ac a) ↔ u ∈ uo a := by
  rw [(m.uo_perm a).mem_iff]
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := List.mem_map.mp h
    exact Function.Involutive.injective m.unit_unit e ▸ hw
  · exact List.mem_map_of_mem

end Motion
end FH.P84S
#print axioms FH.P84S.Motion.ev_ev
#print axioms FH.P84S.Motion.ac_ac
#print axioms FH.P84S.Motion.ac_gd
#print axioms FH.P84S.Motion.ac_am
#print axioms FH.P84S.Motion.uo_perm
#print axioms FH.P84S.Motion.mem_uo
