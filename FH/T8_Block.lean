/-
Blocks of events on a half-open time interval (t,T]. A group of prescribed actions requires no lower bound on its internal gaps.
-/
import FH.T8_Move
import FH.T8_Ker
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

structure Block (R : Finset Site) (d t T : ℝ) (w v : Word) (g : List Action) (K : ℕ) (p : List It) : Prop where
  interval : ∀ x ∈ p, ∀ r, x.has r → t < r ∧ r ≤ T
  order : p.Pairwise ready
  act : (acs p).Perm (g.map atom)
  free : ∀ q ∈ frs p, q.1.ok R ∧ q.1.isPin = false ∧ t ≤ q.2.1 ∧ q.2.2 ≤ T ∧ q.2.2 - q.2.1 = d
  bound : (frs p).length ≤ K
  run : runI p w = some v

variable {d t T U : ℝ} {w v z : Word} {g g' : List Action} {K K' : ℕ} {p p' : List It}

theorem Block.cat (h : Block R d t T w v g K p) (k : Block R d T U v z g' K' p')
    (a : t ≤ T) (b : T ≤ U) : Block R d t U w z (g ++ g') (K + K') (p ++ p') := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx r hr
    rcases List.mem_append.mp hx with hx|hx
    · have q := h.interval x hx r hr; exact ⟨q.1,q.2.trans b⟩
    · have q := k.interval x hx r hr; exact ⟨a.trans_lt q.1,q.2⟩
  · rw [List.pairwise_append]
    exact ⟨h.order,k.order,fun x hx y hy => Or.inl (fun s r hs hr =>
      (h.interval x hx s hs).2.trans_lt (k.interval y hy r hr).1)⟩
  · rw [acs_append,List.map_append]; exact h.act.append k.act
  · rw [frs_append]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨u,v,x,y,e⟩ := h.free _ hq; exact ⟨u,v,x,y.trans b,e⟩
    · obtain ⟨u,v,x,y,e⟩ := k.free _ hq; exact ⟨u,v,a.trans x,y,e⟩
  · rw [frs_append,List.length_append]; exact Nat.add_le_add h.bound k.bound
  · rw [runI_append,h.run]; exact k.run

theorem no_pin : ∀ L, pins L ≤ 0 → ∀ e ∈ L, e.isPin = false
  | [], _ => by simp
  | e :: L, hp => by
    have h : e.isPin = false ∧ pins L ≤ 0 := by
      unfold pins at *
      rw [List.countP_cons] at hp
      cases z : e.isPin <;> simp [z] at hp ⊢; exact hp
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact h.1
    · exact no_pin _ h.2 f hf

theorem widths (d : ℝ) : ∀ (L : List FreeEvent) (a : ℝ), ∀ q ∈ frs (lay d a L), q.2.2 - q.2.1 = d
  | [], _, _, h => by simp [lay,frs] at h
  | e :: L, a, q, h => by
    simp only [lay,frs,List.mem_cons] at h
    rcases h with rfl|h
    · simp
    · exact widths d L _ _ h

theorem moves_block (h : Reach R K 0 w v) (hd : 0 ≤ d) (fit : t + K * d ≤ T) :
    ∃ p, Block R d t T w v [] K p := by
  obtain ⟨L,ok,hl,hp,hr⟩ := h
  have h' : t + L.length * d ≤ T := le_trans (by gcongr) fit
  refine ⟨lay d t L,fun x hx r h1 => ?_,(lay_blt hd L t).imp fun a => Or.inl a,?_,?_,?_,?_⟩
  · obtain ⟨a,b⟩ := lay_has hd L t x hx r h1
    exact ⟨a,b.le.trans h'⟩
  · rw [lay_acs]; exact List.Perm.refl _
  · intro q hq
    obtain ⟨a,b,_,c⟩ := lay_frs hd L t q hq
    exact ⟨ok _ a,no_pin L hp _ a,b,c.trans h',widths _ _ _ _ hq⟩
  · rw [lay_len]; exact hl
  · rw [lay_run]; exact hr

end FH.T8
