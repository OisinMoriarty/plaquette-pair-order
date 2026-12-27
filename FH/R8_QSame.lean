/-
FH.R8_QSame. The fixed G limits are also the limiting D density on a
common subsequence. The proof uses the D-sequence's own prior assertions.
No pressure-identification hypothesis is used to compare the limits.
-/
import FH.R8_QFill
import FH.K_Cst
open MeasureTheory Filter Topology
noncomputable section
namespace FH.R8.Q
open FH FH.DR FH.T.U FH.T.U.X
open FHG (Model Fix3 Pref prm)
open FH.T (caseOf XF XF_ok)
variable [FHGR.U.Item3]
variable {M : Model} {F : Fix3} {rk : RankRule}
   {Cp Cs ps Csep str : ℝ} {dc : DConst} {Df0 : ℝ}

theorem same_of (hF : F.Ok) (hc : CompatP (XF F Cs ps) dc Df0 Cp)
    (hCs : 0 < Cs) (hps : 0 < ps) (hCp : 0 ≤ Cp)
    (h0 : 0 ≤ dc.str) (h16 : dc.str ≤ 16) (hz : FHGR.U.X.HolZ M) :
    SameQ rk M F (XF F Cs ps) Cp dc.str := by
  refine ⟨Df0, fun m g q lim top c p cm hp pri d1 => ?_⟩
  let X := XF F Cs ps
  let C := fun n => setP (c n) (p n)
  let S := fun n => st (C n)
  have hX : FixOk X := XF_ok hF hCs hps
  have deq : ∀ n, (C n).D = (m n).R := by
    intro n
    obtain ⟨H, Ha, e⟩ := cm n
    change (c n).D = _
    rw [e]
    rfl
  have hS : ∀ n, StateOk F.X.P₀ dc (S n) :=
    fun n => st_oku (c := C n) (rk := rk) hX hc (p0 := (c n).P.p) hCp (d1 n) (hp n) (pri n)
  have hs : ∀ n, SPrior_D (AFu rk X Cp) dc (S n) (m n).R := by
    intro n
    rw [← deq n]
    exact st_prioru (c := C n) hc hF.x.gap.1 (p0 := (c n).P.p) hCp (d1 n) (hp n) (pri n)
  have pots : ∀ n, KQ.Sup (S n) (C n).Φ := fun n =>
    KQ.sup_of ⟨rfl, (pri n).old.c11⟩
  have eq : ∀ n, (C n).Φ = Pref M F (m n).q (m n).μ (m n).R := by
    intro n
    obtain ⟨H, Ha, e⟩ := cm n
    change (c n).Φ = _
    rw [e]
    rfl
  have pt (n : ℕ) : Point M F Cp dc (m n) (S n) := by
    refine ⟨(d1 n).trans_eq (deq n), ⟨p n, ?_⟩, hS n, (eq n) ▸ pots n, ?_⟩
    · obtain ⟨H, Ha, e⟩ := cm n
      unfold S C
      rw [e]
      rfl
    · obtain ⟨H, Ha, e⟩ := cm n
      have a := hp n
      rw [e] at a
      exact a
  have seq : Seq M F Cp dc m S g q := ⟨h0, h16, hCs.le.trans hc.c.cμ, top, pt, lim⟩
  obtain ⟨φ, hm, u, h, l⟩ := common_limit (fun j _ => seq.cvx hz j)
    seq.upper (seq.barrier hF hs KQ.p4_AFu) lim.2
  refine ⟨φ, hm, u, to_dens (C := C ∘ φ) (cμ := dc.cμ) (fun n => zero_lt_one.trans_le (d1 _))
    (fun n => ⟨pots _, (hS _).mu, ((pt _).fixed h0).nu, h0⟩) ?_ ?_ l⟩
  · intro z
    filter_upwards [hm.tendsto_atTop.eventually (seq.tilt z)] with n hn
    simp only [Function.comp_apply, deq]
    exact hn
  · intro j hj z
    simp only [Function.comp_apply, deq]
    exact h j hj z

theorem sameQ {T : R5.Tl} (hT : T.Ok) (hF : R5.Itm T F)
    (hCs : 0 < Cs) (hps : 0 < ps) (hCp : 0 ≤ Cp) (h10 : 10 ≤ Csep)
    (h0 : 0 ≤ str) (h16 : str ≤ 16) (hz : FHGR.U.X.HolZ M) :
    SameQ rk M F (XF F Cs ps) Cp str := by
  let X := XF F Cs ps
  let c := K.dcK T F Cs ps Cp Csep str
  obtain ⟨Dx, x1, x2⟩ := df0_exists X.Cst
  obtain ⟨-, d1, cg, cμ, mp, -⟩ := K.dcK_ok hT hF Cs ps Cp h10 str
  have hc : CompatP X c Dx Cp :=
    ⟨⟨cg, cμ, (le_add_of_nonneg_right hCp).trans mp, d1, x1, x2⟩, mp⟩
  exact same_of (dc := c) (rk := rk) (M := M) (F := F) (Cs := Cs) (ps := ps) hF.ok hc hCs hps hCp h0 h16 hz

end FH.R8.Q
#print axioms FH.R8.Q.sameQ
