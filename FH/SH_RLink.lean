/-
  For any permitted slot times the raw tiles in one child agree
  with their parent images. So does its portion of the clock debt.
-/
import FH.SH_RBase
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}
    {J : ℕ} {f : E12 → ℤ} {N : LE → ℕ → ℕ × ℕ → ℤ}
    {Z : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} {w : E12 → ℝ}
    {b : E12 → ZMod 2} {s : (mkD J N b).K → ℝ} {Y : ℝ}
    {m : ℕ} {eq : Fin m ≃ (mkD J N b).K}

structure Link (P : Params) (W : Box) (r : Record) (I : Finset Face) (v : V8) (r' : Record) : Prop where
  raw : RawEmb P.B W r (ch W v) r' (IF v) (emb v)
  fee_eq : ∀ d, tally (fee d (A.junior I v)) r' = ((inh W r v).map (fee d I)).sum

theorem link (S : St Pal P W r J f N Z w Y b s (lK W s eq)) (I : Finset Face) (v : V8) :
    Link P W r I v (rq Pal W r J Z b (lK W s eq) v) := by
  refine ⟨S.raw v, fun d => ?_⟩
  have oldeq (a) (ha : a ∈ inh W r v) : fee d (A.junior I v) a = fee d I a := by
    simp [fee,A.mem_junior,SH.inh_face S.big S.rok v ha]
  have neweq (a) (ha : a ∈ hv (ch W v) (lK W s eq)) : fee d (A.junior I v) a = 0 := by
    have hf : ¬ tch v a.f := by
      obtain ⟨κ,j,he,rfl⟩ := new_face S.big S.wid S.tim S.isL ha
      rw [he]
      exact Fc_not _ _
    simp [fee,A.mem_junior,hf]
  have e : (rq Pal W r J Z b (lK W s eq) v).acts = inh W r v ++ hv (ch W v) (lK W s eq) := rc_acts v
  rw [tally,e,List.map_append,List.sum_append,List.map_congr_left oldeq,
    List.map_congr_left (g := fun _ => 0) neweq]
  simp

theorem Link.carry {r' : Record} (L : Link P W r I v r') (n : Node Pal P c Q lam h x D W r I u) :
    RawFrom P.B Q lam (ch W v) r' (A.junior I v) := by
  intro T hT hf
  obtain ⟨g1,g2⟩ := A.mem_junior.1 hf
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := L.raw T hT (mem_IF.2 g2)
  obtain ⟨U,b0,b1,b2,b3,b4,b5,b6⟩ := n.raw _ a0 (a1 ▸ g1)
  refine ⟨U,b0,b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,
    fun ht => (b5 (a1 ▸ ht)).trans (a5 ht),fun x hx => ⟨fun h => ?_,fun h => ?_⟩⟩
  · exact ((b6 x (by rw [a5 (by rw [h]; rfl)]; exact hx)).1 (a1.trans h)).trans ((a6 x hx).1 h)
  · exact ((b6 x (by rw [a5 (by rw [h]; rfl)]; exact hx)).2 (a1.trans h)).trans ((a6 x hx).2 h)

theorem Link.bad {r' : Record} (L : Link P W r I v r') {T : Tile}
    (hm : T ∈ allTiles P.B (ch W v)) (hf : T.f ∈ A.junior I v) :
    Bad P h (ch W v) r' T ↔ Bad P h W r (emb v T) := by
  obtain ⟨-,a1,-,a3,a4,a5,a6⟩ := L.raw T hm (Finset.mem_inter.1 hf).2
  exact bad_iff_raw a1 a3 a4 a5 a6

theorem Link.flux {r' : Record} (L : Link P W r I v r') {T : Tile}
    (hm : T ∈ allTiles P.B (ch W v)) (hf : T.f ∈ A.junior I v) :
    FH.flux P (ch W v) r' T = FH.flux P W r (emb v T) := by
  obtain ⟨-,a1,-,-,a4,a5,a6⟩ := L.raw T hm (Finset.mem_inter.1 hf).2
  exact (flux_of_raw a1 a4 a5 a6).1.symm

#print axioms link
#print axioms Link.bad
end FH.QG.SH.R
