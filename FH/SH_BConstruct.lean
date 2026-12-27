/-
  Operation B. Use the balanced shell tables to choose actual moves,
  windows and seam words. The all-port construction supplies ShellDat,
  including the common crossing order and its volume.
-/
import FH.SH_BOrdinary
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF FH.Fin Finset Classical
variable {Q : Box} {m b k : ℕ} {P : Params} {r : CellRec} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A a ω : ℝ}
    {d : Frame Q m b r} {s : All (Entry b P m F Fp) b r → ℝ}
    {lam : Record} {L : List Ev} {v : V3_D}

def buildKit (d : Frame Q m b r) (hp : PortsB Pal P a ω k v Q lam)
    (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) : Kit where
  U := Entry b P m F Fp
  fin := inferInstance
  E := stdE d Pal
  lo := stdLo d Pal
  words := d.words Pal P lam F Fp
  anchor := setAnchor d hp F

theorem build_reads (h : Law d Pal P F A) (hp : PortsB Pal P a ω k v Q lam)
    (hs : (buildKit d hp F Fp).chosen Q m Pal s)
    (hl : Play ((buildKit d hp F Fp).moves Q m b r) s L) : Reads d Pal A lam s L := by
  refine ⟨h, hp.std, hs.std, hs.raw, hl, ?_⟩
  intro i j he
  by_contra hn
  have e := hs.sep i j hn
  rw [he, sub_self, abs_zero] at e
  exact (width_pos d.geo i).not_ge e

theorem construction (Pal : Palette) : Construction Pal := by
  intro Q m b k K r P c lam a Mv ω v F Fp d ho en hk hd hf hn hp ha hw hv hs hF hP he
  have h := make_law d ho hd hf hn ha hv hs he
  refine ⟨buildKit d hp F Fp, h.count en hk,
    fun x _ => d.words_first x, fun x _ => d.words_last x,
    fun _ hx => d.words_low hx, fun _ hx => d.words_high hx,
    fun _ _ _ hg ht _ hx => d.words_copy hg ht hx, ?_, h.std_ok,
    fun _ _ hi => h.cross hi, fun _ _ hi => h.miss hi, fun t ht _ hu => h.clock t ht hu, ?_⟩
  · intro u hu f hnf
    change |setAnchor d hp F u f| ≤ _
    rw [setAnchor]
    split
    · exact outer_lim hp ha hw hv (Frame.in_range hu en) f
    next hr => exact h.anchors (((which_face hu f).resolve_left hr).resolve_left hnf)
  · intro s hs L hl u hu f hnf
    exact (build_reads h hp hs hl).ordinary ho en hp hF hP hu hnf

end FH.QG.SH.B

namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.R4 FH.BR
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}

theorem shell_dat (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N) :
    ShellDat A G14 P₀ c Pal := B.shell_of hfit hnum (B.construction Pal)

theorem op_b (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    {O : Params → Box → Record → Prop} (hO : ∀ P Q l, (∀ b ∈ l.acts, b.kind = .half) → O P Q l)
    {cH C₁ Cρ : ℝ} (hcH : 0 < cH)
    (h8 : ∀ k₀', KOk P₀ c k₀' → D8atO (fun S => Supp S.Φ) O P₀ (c.kk k₀') Pal cH C₁ Cρ) :
    OpBS A G14 P₀ c Pal :=
  OpB_S hO hcH h8 (shell_dat hfit hnum)

#print axioms B.construction
#print axioms shell_dat
#print axioms op_b
end FH.QG.SH
