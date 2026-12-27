/-
TT: translation of the actions of the torus. A bond keeps its first site, across a seam too.
-/
import FH.TT_Map
import FH.CT_Units
import FH.CT_Safe
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6
open FH.CT.Tile (unp tp_unp unp_tp)
variable {d J : ℕ} [NeZero d] [NeZero J]

theorem mv_mv (w : Site) (x : Pl d) : mv (-w) (mv w x) = x := (mv w).symm_apply_apply x
theorem mv_mv' (w : Site) (x : Pl d) : mv w (mv (-w) x) = x := (mv w).apply_symm_apply x
def an (w x : Site) : Site := unp (mv (d:=d) w (tp d x))
theorem mv_nbr (w x : Site) (b : Bool) : tp d (nbr (an (d:=d) w x) b) = mv w (tp d (nbr x b)) := by
  have e : ∀ y : Site, tp d (nbr y b) = tp d (nbr (unp (tp d y)) b) := by
    intro y
    rw [show unp (tp d y) = FHG.redT d y from P84S.lift_tp y,← P84S.tp_red (nbr y b),
      ← P84S.tp_red (nbr (FHG.redT d y) b),R4.red_nbr (R4.red_red y) b]
  unfold an
  rw [mv_tp,← e,mv_tp]
  cases b
  · refine congrArg (tp d) (Prod.ext ?_ ?_) <;> (simp [nbr]; try ring)
  · refine congrArg (tp d) (Prod.ext ?_ ?_) <;> (simp [nbr]; try ring)

def fr (d : ℕ) [NeZero d] (w : Site) : FreeEvent → FreeEvent
  | .move x b m n p q => .move (an (d:=d) w x) b m n p q
  | .pin x m p => .pin (an (d:=d) w x) m p
def ev (w : Site) (e : EvT d) : EvT d := ⟨fr d w e.1,evo_mem.2 (by
  have h := evo_mem.1 e.2
  rcases e with ⟨e,_⟩
  cases e <;> exact ⟨CT.Tile.dom _,h.2⟩)⟩
def one (w : Site) (u : Pl d × Letter × Letter) : Pl d × Letter × Letter := (mv w u.1,u.2)
def ac (w : Site) : Ac d → Ac d
  | .inl e => .inl (ev w e)
  | .inr p => .inr (p.1.map (one w),p.2)

theorem ev_back (w : Site) (e : EvT d) : ev (-w) (ev w e) = e := by
  have h := evo_mem.1 e.2
  apply Subtype.ext
  rcases e with ⟨e,_⟩
  have k : ∀ x ∈ (FHG.tbox d 1).sites, an (d:=d) (-w) (an (d:=d) w x) = x := by
    intro x hx
    unfold an
    rw [tp_unp,mv_mv,unp_tp hx]
  cases e
  · exact congrArg (fun x => FreeEvent.move x _ _ _ _ _) (k _ h.1)
  · exact congrArg (fun x => FreeEvent.pin x _ _) (k _ h.1)
def evE (w : Site) : EvT d ≃ EvT d := ⟨ev w,ev (-w),ev_back w,fun e => by simpa using ev_back (-w) e⟩
theorem ac_back (w : Site) (a : Ac d) : ac (-w) (ac w a) = a := by
  rcases a with e|⟨l,s⟩
  · exact congrArg Sum.inl (ev_back w e)
  · refine congrArg Sum.inr (Prod.ext ?_ rfl)
    change (l.map (one w)).map (one (-w)) = l
    rw [List.map_map]
    refine (List.map_congr_left fun u _ => ?_).trans (List.map_id _)
    exact Prod.ext (mv_mv w u.1) rfl
theorem ac_back' (w : Site) (a : Ac d) : ac w (ac (-w) a) = a := by simpa using ac_back (-w) a
theorem uo_ac (w : Site) (a : Ac d) : uo (ac w a) = (uo a).map (one w) := by
  rcases a with ⟨x,hx⟩|p
  · cases x with
    | pin x m p =>
      simp only [uo,ac,ev,fr,FreeEvent.units,List.map_cons,List.map_nil,one]
      rw [an,tp_unp]
    | move x b m n p q =>
      simp only [uo,ac,ev,fr,FreeEvent.units,List.map_cons,List.map_nil,one,mv_nbr]
      rw [an,tp_unp]
  · rfl
theorem one_inj (w : Site) : Function.Injective (one (d:=d) w) := by
  intro u v h
  have h' : (mv w u.1,u.2) = (mv w v.1,v.2) := h
  rw [Prod.mk.injEq] at h'
  exact Prod.ext ((mv w).injective h'.1) h'.2
theorem mem_uo {w : Site} {a : Ac d} {u} : one w u ∈ uo (ac w a) ↔ u ∈ uo a := by
  rw [uo_ac]
  exact List.mem_map_of_injective (one_inj w)
theorem all_uo {w : Site} {a : Ac d} {p : Pl d × Letter × Letter → Prop} :
    (∀ u ∈ uo (ac w a), p u) ↔ ∀ u ∈ uo a, p (one w u) := by rw [uo_ac,List.forall_mem_map]
theorem tu_ac (w : Site) (a : Ac d) (x : Pl d) : tu (ac w a) (mv w x) = tu a x := by
  unfold tu
  rw [uo_ac,List.find?_map]
  have : ((fun u : Pl d × Letter × Letter => decide (u.1 = mv w x)) ∘ one w) = fun u => decide (u.1 = x) := by
    funext u
    exact decide_eq_decide.2 (mv w).injective.eq_iff
  rw [this,Option.map_map]; rfl
theorem gd_ac {w : Site} {a : Ac d} (h : gd a) : gd (ac w a) := by
  cases a with
  | inl _ => trivial
  | inr p =>
    obtain ⟨x,l,r,s,rfl⟩ := h
    exact ⟨mv w x,l,r,s,rfl⟩
theorem mk_ac (w : Site) (a : Ac d) : isMk (ac w a) = isMk a := by cases a <;> rfl
theorem pn_ac (w : Site) (a : Ac d) : isPn (ac w a) = isPn a := by rcases a with ⟨_|_,_⟩|_ <;> rfl
theorem am_ac (P : Params) (g : ℝ) (w : Site) (a : Ac d) : am P g (ac w a) = am P g a := by
  rcases a with ⟨_|_,_⟩|_ <;> rfl
theorem ta_ac (hor : Bool) (y : C.Fld) (w : Site) (a : Ac d) : ta hor y (ac w a) = ta hor y a := by
  rcases a with ⟨_|_,_⟩|_ <;> rfl

/-- translation of a timed action -/
def tk (w : Site) (c : Fin (J+1)) (a : ℝ × Ac d) : ℝ × Ac d := (turn c a.1,ac w a.2)
theorem tk_back (w : Site) (c : Fin (J+1)) {a : ℝ × Ac d} (h : 0 ≤ a.1 ∧ a.1 < J) :
    tk (-w) (other c) (tk w c a) = a := Prod.ext (turn_back c h) (ac_back w a.2)
end FH.TT
#print axioms FH.TT.ev_back
#print axioms FH.TT.uo_ac
#print axioms FH.TT.tu_ac
