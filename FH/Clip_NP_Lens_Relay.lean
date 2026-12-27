/-
A general conditional convergence step. Slip is the relation on the two
drawn histories. It only needs exact label and flag reads and convergence
of earlier summands whose support hits the present box.
-/
import FH.Clip_NP_Lens_Block
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

variable {M : PM} {g : ℝ}
  {A : Finset M.Cell → M.Hist → M.Hist → Prop}
  {U : Pot M} {F : Fam M g} {L : Label M g} {j : ℕ} {x : M.Pt}
  {G : ML M} {Q : M.Cb} {n : ℕ} {q : Tr M n}
  (f : Basis A j U F)
local notation "Rj" => f.c.Rj f.R₀ j

abbrev extAt (q : Tr M n) (i : Fin n) (G : ML M) (a : M.Hist) :=
  M.ext (q.2 i) a G
structure Relay (f : Basis A j U F) (L : Label M g) (q : Tr M n) (i : Fin n)
    (G : ML M) (a : M.Hist) (b : ℕ → M.Hist)
    (Slip : M.Hist → (ℕ → M.Hist) → Prop) : Prop where
  tq : TCl L.anchor (f.c.Rj f.R₀ j) q
  adm : ∀ᶠ m in atTop, M.adm g (q.2 i) (extAt q i G a) = M.adm g (q.2 i) (extAt q i G (b m))
  same : ∀ᶠ m in atTop, SameMass M g (q.2 i) (extAt q i G a) (extAt q i G (b m))
  draw : ∀ W, (∀ z ∈ W, 0 < M.depth (q.2 i) (M.mcell z)) →
    ∀ H : M.Hist → ℂ, Measurable H → ∀ C : ℝ, (∀ z, ‖H z‖ ≤ C) →
    (∀ w v, Slip w v → Tendsto (fun m => H (v m)) atTop (𝓝 (H w))) →
    Tendsto (fun m => ∫ z, H z ∂M.ker g (q.2 i) W (extAt q i G (b m))) atTop
      (𝓝 (∫ z, H z ∂M.ker g (q.2 i) W (extAt q i G a)))
  effect : ∀ w v, Slip w v → ∀ k, ¬ Disjoint (U.sup k) (M.cells (q.2 i)) →
    ∀ W, Tendsto (fun m => U.val k (v m) W 0) atTop (𝓝 (U.val k w W 0))
  coeff : ∀ w v, Slip w v → ∀ᶠ m in atTop, A L.S w (v m)
  flag : ∀ w v, Slip w v → ∀ W, ∀ᶠ m in atTop, ∀ l,
    M.I g (q.2 l) w W = M.I g (q.2 l) (v m) W

variable {f} {a : M.Hist} {b : ℕ → M.Hist} {Slip : M.Hist → (ℕ → M.Hist) → Prop}
  {i : Fin n} (r : Relay f L q i G a b Slip)
include r

theorem Relay.exp {w v} (h : Slip w v) (W : ML M) :
    Tendsto (fun m => Complex.exp (U.on (M.cells (q.2 i)) 0 (v m) W)) atTop
      (𝓝 (Complex.exp (U.on (M.cells (q.2 i)) 0 w W))) :=
  (f.total _ W _ _ fun k hk => r.effect _ _ h k hk W).cexp

theorem Relay.den :
    Tendsto (fun m => Dint (g:=g) U 0 (q.2 i) (extAt q i G (b m))) atTop
      (𝓝 (Dint (g:=g) U 0 (q.2 i) (extAt q i G a))) := by
  letI := f.mG
  simp only [Dint,f.md.balg.wi0,one_mul]
  refine r.draw ∅ (fun z hz => (Finset.notMem_empty _ hz).elim) _ ?_ f.E
    (fun w => f.ebd (r.tq i) w ∅) (fun _ _ h => r.exp h _)
  exact Complex.measurable_exp.comp ((on_measQ f.md f.st.pot 0).comp
    (measurable_const (a := q.2 i) |>.prodMk
      ((measurable_id (α := M.Hist)).prodMk (measurable_const (a := (∅ : ML M))))))

theorem Relay.one (t : Test f L) {θ : L.Θ} (ht : Gd L t.gd θ) :
    Tendsto (fun m => t.r q i (extAt q i G (b m)) θ) atTop
      (𝓝 (t.r q i (extAt q i G a) θ)) := by
  refine r.draw _ (t.deep (r.tq i) θ) _ (t.meas q i (extAt q i G a) θ) _
    (t.size r.tq i ht) ?_
  intro w v h
  let W := L.marks θ.1
  let Z (u : M.Hist) : ℂ :=
    ∏ l ∈ Finset.univ.filter (· < i), ((1 - M.I g (q.2 l) u W : ℝ) : ℂ)
  have hz : ∀ᶠ m in atTop, Z w = Z (v m) := (r.flag _ _ h W).mono fun m hm => by
    unfold Z
    simp only [hm]
  simp only [NIh,f.md.balg.wi0,one_mul]
  refine (((r.exp h W).mul_const (t.h ((w,W),θ))).mul_const (Z w)).congr' ?_
  exact ((r.coeff _ _ h).and hz).mono fun m hm => by
    dsimp only
    rw [t.rd θ ht _ _ W hm.1,hm.2]

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.Relay.den
#print axioms FH.RiskH.NP.Lens.Relay.one
