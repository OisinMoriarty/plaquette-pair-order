/-
  Removing only caps preserves the prescribed path, each flag trial and the exterior, and gives a legal unrestricted wall.
-/
import FH.SH_IOffer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

theorem stripped (h : Admitted P H Q lam) : Unrestr Q (strip lam) := by
  intro a ha
  obtain ⟨ha,hk⟩ := List.mem_filter.mp ha
  have hk := of_decide_eq_true hk
  have hn : a.kind ≠ .added := fun he => by
    have e : a ∈ lam.added := List.mem_filter.mpr ⟨ha,decide_eq_true he⟩
    rw [h.2.1] at e
    exact List.not_mem_nil e
  have hh : a.kind = .half := by cases e : a.kind <;> simp_all
  obtain ⟨hx,ht,hu,hv,hf⟩ := h.1 a ha
  have hf := hf hn
  have hv := (hv hh).1
  refine ⟨hh,hx,ht,hu,a.f,?_⟩
  cases e : a.f <;> rw [e] at hf hv <;> try contradiction
  all_goals
    simp only [faceDepth]
    rw [hf.2 hh];push_cast;linarith

theorem strip_wall (h : FH.U.WitOk rk w c Cb) : Unrestr w.Q (strip w.wall) := by
  have hw := h.wall
  split_ifs at hw
  · exact stripped hw.1
  · exact fun a ha => hw a (List.mem_of_mem_filter ha)

theorem strip_ext (h : FH.U.ExtOk E Q lam) : FH.U.ExtOk E Q (strip lam) := by
  cases E with
  | open_ => trivial
  | cond => exact ⟨⟨h.1.out,h.1.lo⟩,h.2⟩

theorem strip_pres (Q : Box) (G : Graph) (lam : Record) :
    presG Q (strip lam) G = presG Q lam G := by
  simp [presG,strip,List.filter_filter]

theorem strip_rec (rk : RankRule) (Q : Box) (G : Graph) (lam : Record) (fl : FreeList) (T : Box) :
    candRec rk ⟨Q,strip lam,G,fl,false⟩ T = candRec rk ⟨Q,lam,G,fl,false⟩ T := by
  simp only [candRec,MHist.word,MHist.pres,Bool.false_eq_true,if_false,strip_pres]
  rfl

#print axioms strip_wall
#print axioms strip_ext
#print axioms strip_rec
end FH.QG.SH.Gauge
