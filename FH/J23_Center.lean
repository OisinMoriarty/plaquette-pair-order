/- Price the centered trace at a single fixed address. -/
import FH.J23_One
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}

variable {q : Slot} {U : ℝ}


def item (P : Params) (a : ℝ) (v : V3_D) (r : Record) (p : Box × Tile) :=
  p.2.width p.1 ^ 3 * hfun (flux P p.1 r p.2 / p.2.width p.1 ^ 2 - a * p.2.f.dot v)

def value (P : Params) (a : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (cp : ℕ) (lam : Record) (o : Site) (q : Slot)
    (u : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  er (item P a v (readAt Q k hk cp lam o u t ℓ) (addr (plot Q k cp o u t) k q))

lemma value_meas (P : Params) (a : ℝ) (v : V3_D) (Q : Box) (k : ℕ) (hk : 5 ≤ k)
    (cp : ℕ) (lam : Record) (o : Site) (q : Slot) (u : Draw Q.s k cp) (t : ℝ) :
    Meas (value P a v Q k hk cp lam o q u t) := by
  let V := plot Q k cp o u t
  let r := (tile q).width (cell V k q)
  exact J22.price_meas P (coreBox V k hk) (cell V k q) (tile q) lam
    (fun x => er (r^3 * hfun (x/r^2 - a*(tile q).f.dot v)))

def factor (U : ℝ) (v : V3_D) := 2 * n3 v ^ 2 + 2 * U

def tariff (σ a F r : ℝ) := r^3 * (F * (a^2 + r^(σ-1)))

lemma value_cost (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (h : q ∈ slots k j) (o : Site) (v : V3_D) :
    J12.Cost S b Q lam (value S.P a v Q k s.hk cp lam o q)
      (er (tariff S.P.σ a (factor U v) (radius Q.s k j))) := by
  let r := radius Q.s k j
  let u := 2*(a^2*n3 v^2)
  have rp : 0 < r := (by norm_num : (0:ℝ) < 8192).trans_le (setup s l h).1
  have cp' : J12.Cost S b Q lam (fun (_ : Draw Q.s k cp) _ _ => er u) (er u) :=
    J12.of_bound fun _ _ _ => (J11.hist_const u).le
  obtain ⟨Φ,sup⟩ := s.rep
  have t := (open_cost s l h o).mul (er 2) ENNReal.ofReal_ne_top
  refine ((cp'.add t sup (fun _ _ _ _ _ => measurable_const)).mul (er (r^3))
    ENNReal.ofReal_ne_top).mono (fun i t _ => J11.hist_mono fun ℓ => ?_) ?_
  · unfold value item
    simp only [addr,width h]
    change er (r^3 * hfun (_/r^2 - a*_)) ≤ er (r^3) * _
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ r^3)]
    refine mul_le_mul_left' ((ENNReal.ofReal_le_ofReal (center _ _ _ _)).trans_eq ?_) _
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num) (hfun_nonneg _)),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    rfl
  · have uu := s.up
    have up : 0 ≤ u := by unfold u;positivity
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),← ENNReal.ofReal_add up
      (show 0 ≤ 2*(U*(a^2+r^(S.P.σ-1))) by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ r^3)
    unfold u factor
    nlinarith [show 0 ≤ n3 v^2 * r^(S.P.σ-1) by positivity]

end FH.J23
#print axioms FH.J23.value_cost
