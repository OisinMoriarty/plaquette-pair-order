/-
Ordinary moves connect any two mobile words at the same bit count and parity. Prepare all required sites at once, leaving a blank outside those sites.
-/
import FH.T8_Target
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

variable {g : List Action} {w v : Word}

theorem connect (h : R7.Rect R D) (hm : Mobile R w) (hv : Mobile R v)
    (hn : count R w = count R v) (hp : parity R w = parity R v) (hx : ∀ x ∉ R, w x = v x) :
    Reach R (moves R.card D) 0 w v := by
  obtain ⟨w₁,r₁,b₁⟩ := mob hm
  obtain ⟨w₂,r₂,a⟩ := clean h R.card w₁ ns_le b₁
  obtain ⟨v₁,s₁,c₁⟩ := mob hv
  obtain ⟨v₂,s₂,b⟩ := clean h R.card v₁ ns_le c₁
  have r := r₁.tr0 r₂
  have s := s₁.tr0 s₂
  have p := R7.fin h a b (r.inv.1.trans (hn.trans s.inv.1.symm))
    (r.inv.2.trans (hp.trans s.inv.2.symm)) (fun x m => by rw [r.out m,s.out m,hx x m])
  exact ((r.tr0 p).tr0 s.symm).mono (by unfold moves; omega) le_rfl

theorem requests (d : g.Pairwise fun a b => a.u.x ≠ b.u.x) :
    ∃ u : Word, ∀ a ∈ g, u a.u.x = a.u.a := by
  induction g with
  | nil => exact ⟨fun _ => .e,by simp⟩
  | cons a g ih =>
    obtain ⟨hd,d⟩ := List.pairwise_cons.mp d
    obtain ⟨u,hu⟩ := ih d
    refine ⟨Function.update u a.u.x a.u.a, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact Function.update_self _ _ _
    · rw [Function.update_of_ne (hd b hb).symm, hu b hb]

def atom (a : Action) : Timed := ⟨a.t,[a.u],false⟩
def dp (g : List Action) : ZMod 2 := (g.map fun a => a.u.dpar).sum

theorem play (d : g.Pairwise fun a b => a.u.x ≠ b.u.x)
    (inside : ∀ a ∈ g, a.u.x ∈ R) (hu : ∀ a ∈ g, w a.u.x = a.u.a)
    {y : Site} (hy : y ∈ R) (hn : ∀ a ∈ g, y ≠ a.u.x) (hblank : w y = .e) :
    ∃ v, run (g.map atom) w = some v ∧ count R v = count R w + sumDn g ∧
      parity R v = parity R w + dp g ∧ Mobile R v := by
  induction g generalizing w with
  | nil =>
    exact ⟨w,rfl,by simp [sumDn],by simp [dp],Or.inl ⟨y,hy,by rw [hblank];rfl⟩⟩
  | cons a g ih =>
    obtain ⟨h,d⟩ := List.pairwise_cons.mp d
    let w' := Function.update w a.u.x a.u.a'
    have ap : a.u.app w = some w' := by unfold Unit1.app; rw [if_pos (hu a List.mem_cons_self)]
    obtain ⟨n,p⟩ := FH.Fin.app_count ap (inside _ List.mem_cons_self)
    obtain ⟨v,rv,nv,pv,m⟩ := ih (w := w') d (fun b hb => inside b (List.mem_cons_of_mem _ hb))
      (fun b hb => by unfold w'; rw [Function.update_of_ne (h b hb).symm]; exact hu b (List.mem_cons_of_mem _ hb))
      (fun b hb => hn b (List.mem_cons_of_mem _ hb))
      (by unfold w';rw [Function.update_of_ne (hn _ List.mem_cons_self),hblank])
    refine ⟨v, ?_, ?_, ?_, m⟩
    · simpa only [List.map_cons,atom,run,runUnits,ap,Option.bind_some] using rv
    · simp [nv,n,sumDn,add_assoc]
    · simp [pv,p,dp,add_assoc]

theorem stage (h : R7.Rect R D) (hm : 16 ≤ R.card) (hw : Mobile R w)
    (hc : |(count R w : ℝ) - R.card| ≤ (R.card : ℝ) / 4)
    (hs : 8 * g.length ≤ R.card) (d : g.Pairwise fun a b => a.u.x ≠ b.u.x)
    (inside : ∀ a ∈ g, a.u.x ∈ R) :
    ∃ u v, Reach R (moves R.card D) 0 w u ∧ run (g.map atom) u = some v ∧
      count R v = count R w + sumDn g ∧ parity R v = parity R w + dp g ∧ Mobile R v := by
  obtain ⟨z,hz⟩ := requests d
  let T := (g.map fun a => a.u.x).toFinset
  have sub : T ⊆ R := fun x hx => by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact inside a ha
  have small : T.card ≤ g.length := (List.toFinset_card_le (g.map fun a => a.u.x)).trans (by rw [List.length_map])
  obtain ⟨u,hn,hp,out,fix,y,hy,ny,bl⟩ := force w z sub ((Nat.mul_le_mul_left 8 small).trans hs) hm hc
  have mt : ∀ a ∈ g, a.u.x ∈ T := fun a ha => List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have mu : Mobile R u := .inl ⟨y,hy,by rw [bl];rfl⟩
  obtain ⟨v,hv,nv,pv,m⟩ := play d inside (fun a ha => (fix _ (mt a ha)).trans (hz _ ha))
    hy (fun a ha he => ny (he.symm ▸ mt _ ha)) bl
  exact ⟨u,v,connect h hw mu hn.symm hp.symm (fun x hx => (out x hx).symm),hv,
    by rw [nv,hn],by rw [pv,hp],m⟩

end FH.T8
