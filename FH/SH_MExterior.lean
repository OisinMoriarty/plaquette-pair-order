/-
  The potential estimate for the actual marked histories and the exterior on the parent wall.
-/
import FH.SH_MPath
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

open FH.BR
variable {u v : ι → Word} {ε₀ : ℝ} {Φ : MPot} {e : ExtM}

theorem Valid.inside (h0 : Valid Q lam G ℓ) (hw : Unrestr Q lam)
    (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1) :
    ∀ a ∈ events lam Q G ℓ, Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ y ∈ a.us, y.x ∈ Q.sites := by
  intro a ha
  rcases List.mem_append.1 ((chron_perm _).mem_iff.1 ha) with h|h
  · rcases List.mem_append.1 h with h|h
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.1 h
      obtain ⟨-,h1,h2,h3,-⟩ := hw c hc
      exact ⟨h2,h3,fun _ hu => by rw [List.mem_singleton.1 hu];exact h1⟩
    · exact ⟨(node_t h).1,(node_t h).2,node_o h⟩
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 h
    refine ⟨(ht y hy).1,(ht y hy).2,fun a ha => ?_⟩
    have he := h0.1 y hy
    cases h' : y.2 with
    | move =>
      rw [h'] at he
      simp only [tmE,h',FreeEvent.units,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      exacts [he.1,he.2.1]
    | pin =>
      rw [h'] at he
      simp only [tmE,h',FreeEvent.units,List.mem_cons,List.not_mem_nil,or_false] at ha
      rw [ha];exact he.1

def pot (Φ : MPot) (e : ExtM) (Q : Box) (lam : Record) (G : Graph) (ℓ : List Ev) :=
  PhiOnM Φ Q e G.marks ⟨lam.wlo,events lam Q G ℓ⟩

theorem Paths.potential (p : Paths I B Q lam G L ℓ u v) (D : Dv I B Q S)
    (hΦ : FH.U.PotOkM ε₀ Φ) (he : FH.U.ExtOk e Q lam)
    (h0 : Valid Q lam G ℓ) (hw : Unrestr Q lam)
    (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1) :
    |pot Φ e Q lam G ℓ - ∑ i ∈ I, pot Φ .open_ (B i) (recP (B i) lam L (u i) (v i))
      G (part (B i) ℓ)| ≤ 2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀) := by
  have he' : FHGR.U.ExtOk (FH.T.sX e) Q lam :=
    by cases e <;> exact he
  obtain ⟨v₀,hr,hv⟩ := h0.2
  obtain ⟨h2,h3⟩ := ext_agree he' (chron_so _) (h0.inside hw ht) hr hv
  have eq := phi_marked G.marks D (ε₀:=ε₀) (Φ:=Φ) ⟨FH.T.potOk_iff.2 hΦ.toPotOkM,hΦ.empty,hΦ.conn⟩ p.agree h2 h3
  rw [← FH.T.phi_eq, FH.T.tX_sX] at eq
  exact eq

theorem Paths.occupation (p : Paths I B Q lam G L ℓ u v) (D : Dv I B Q S) :
    FH.occupation Q lam.wlo (events lam Q G ℓ) =
      ∑ i ∈ I, FH.occupation (B i) (u i) (act (B i) lam G L ℓ (u i) (v i)) :=
  occ_split D _ _ p.word

#print axioms Paths.potential
#print axioms Paths.occupation
end FH.QG.SH.MF
