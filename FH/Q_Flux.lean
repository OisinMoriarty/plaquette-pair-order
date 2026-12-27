/-
FH.Q_Flux: the record of a child (`FH.QG.rP` with the crossings of FH.Q_Port): standard ports and prescribed integer fluxes on the internal lateral faces on every level, the inherited data on the outer faces, and the net count
and parity contributed by the new crossings. No axioms, no `sorry`.
-/
import FH.Q_Face
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
/-! ## additive functions on the hierarchy -/
def Addv {A : Type*} [AddCommMonoid A] (N : ℕ → ℕ × ℕ → A) : Prop := ∀ j k, N j k = ∑ c, N (j + 1) (kid k c)
theorem kid_lt' {j : ℕ} {k : ℕ × ℕ} (h1 : k.1 < 2 ^ j) (h2 : k.2 < 2 ^ j) (i : Fin 4) : (kid k i).1 < 2 ^ (j + 1) ∧ (kid k i).2 < 2 ^ (j + 1) := by
  have := i.2
  simp only [kid, pow_succ]; constructor <;> omega
theorem addv_ext {A : Type*} [AddCommMonoid A] {N N' : ℕ → ℕ × ℕ → A} (h : Addv N) (h' : Addv N') {J : ℕ} (e : ∀ k : ℕ × ℕ, k.1 < 2 ^ J → k.2 < 2 ^ J → N J k = N' J k) :
    ∀ j ≤ J, ∀ k : ℕ × ℕ, k.1 < 2 ^ j → k.2 < 2 ^ j → N j k = N' j k := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction d generalizing j with
  | zero => exact e
  | succ d ih =>
    intro k h1 h2
    rw [h, h']
    refine Finset.sum_congr rfl fun c _ => ?_
    have := kid_lt' h1 h2 c
    exact ih (j + 1) (by rw [show j + 1 + d = j + (d + 1) by ring]; exact e) _ this.1 this.2
theorem range_two {A : Type*} [AddCommMonoid A] (n : ℕ) (g : ℕ → A) : ∑ k ∈ Finset.range (2 * n), g k = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
theorem addv_sum {A : Type*} [AddCommMonoid A] {N : ℕ → ℕ × ℕ → A} (h : Addv N) (j : ℕ) : ∑ a ∈ Finset.range (2 ^ j), ∑ b ∈ Finset.range (2 ^ j), N j (a, b) = N 0 (0, 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih, pow_succ, mul_comm, range_two]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [range_two, range_two, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h j (a, b), Fin.sum_univ_four]
    simp only [kid]; norm_num; abel
theorem fin_range {A : Type*} [AddCommMonoid A] (n : ℕ) (g : ℕ → ℕ → A) : ∑ k : Fin n × Fin n, g k.1 k.2 = ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, g a b := by
  rw [Fintype.sum_prod_type, Finset.sum_range]; exact Finset.sum_congr rfl fun a _ => (Finset.sum_range (g a)).symm
variable {Q : Box} {D : PD} {Pal : Palette} {s : D.K → ℝ} {lam : Record} {wm : Word} {L : List Ev}
/-- the record of the child `v` -/
abbrev rc (Q : Box) (lam : Record) (wm : Word) (L : List Ev) (v : V8) : Record := rP (ch Q) Q lam wm L v
theorem rc_acts (v : V8) : (rc Q lam wm L v).acts = inh Q lam v ++ hv (ch Q v) L := rfl
theorem Fc_not (e : LE) (i : Fin 2) : ¬ tch (cv e i) (Fc e.1 i) := by
  unfold cv Fc; rcases f2 e.1 with h | h <;> rw [h] <;> rcases f2 i with rfl | rfl <;> simp [tch]
theorem Fc_lat (d i : Fin 2) : (Fc d i).temporal = false := by
  unfold Fc; rcases f2 d with rfl | rfl <;> rcases f2 i with rfl | rfl <;> rfl
/-- the face of a new action never lies on the box -/
theorem new_face (h : Big Q) (hW : Wid Q D.J) (hT : Tim D Pal Q s) (hL : IsL D Q s L) {v : V8} {a : Action} (ha : a ∈ hv (ch Q v) L) : ∃ κ : D.K, ∃ i : Fin 2, v = cv κ.1.1 i ∧ a = aK D Q s i κ := by
  classical
  have : a ∈ ((hv (ch Q v) L : List Action) : Multiset Action) := ha
  rw [hv_new h hW hT hL, Multiset.mem_sum] at this
  obtain ⟨κ, -, h1⟩ := this
  rw [Multiset.mem_sum] at h1
  obtain ⟨i, -, h2⟩ := h1
  split_ifs at h2 with h3
  · exact ⟨κ, i, h3, Multiset.mem_singleton.1 h2⟩
  · simp at h2
/-- raw faces: the tiles of the box -/
theorem on_raw (h : Big Q) (hR : Rok Q lam) (hW : Wid Q D.J) (hT : Tim D Pal Q s) (hL : IsL D Q s L) (v : V8) {T : Tile} (hf : tch v T.f) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    onTile (ch Q v) (rc Q lam wm L v) T = onTile Q lam (emb v T) := by
  classical
  have e : onTile (ch Q v) (rc Q lam wm L v) T = (inh Q lam v ++ hv (ch Q v) L).filter fun a => a.f = T.f ∧ a.foot ∈ T.region (ch Q v) := by
    unfold onTile; rw [rc_acts]
  rw [e, List.filter_append, on_inh h hR v hf h1 h2, List.filter_eq_nil_iff.2 fun a ha => ?_, List.append_nil]
  obtain ⟨κ, i, rfl, rfl⟩ := new_face h hW hT hL ha
  simp only [decide_eq_true_eq]; rintro ⟨h3, -⟩
  have : tch (cv κ.1.1 i) (Fc κ.1.1.1 i) := by rw [← h3] at hf; exact hf
  exact Fc_not _ _ this
theorem on_int (h : Big Q) (hR : Rok Q lam) (hW : Wid Q D.J) (hT : Tim D Pal Q s) (hL : IsL D Q s L) (e : LE) (i : Fin 2) (k1 k2 : Fin (2 ^ D.J)) :
    ((onTile (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k1, k2⟩ : List Action) : Multiset Action) = ∑ r : Fin (D.lets (e, k1, k2)).length, {aK D Q s i ⟨(e, k1, k2), r⟩} := by
  classical
  rw [← on_new h hW hT hL e i k1 k2]
  have e' : onTile (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k1, k2⟩ = (inh Q lam (cv e i) ++ hv (ch Q (cv e i)) L).filter fun a => a.f = Fc e.1 i ∧ a.foot ∈ (⟨Fc e.1 i, D.J, k1, k2⟩ : Tile).region (ch Q (cv e i)) := by
    unfold onTile; rw [rc_acts]
  rw [e', List.filter_append, List.filter_eq_nil_iff.2 fun a ha => ?_, List.nil_append]
  simp only [decide_eq_true_eq]; rintro ⟨h3, -⟩
  have := inh_face h hR _ ha; rw [h3] at this
  exact Fc_not _ _ this
def sg (i : Fin 2) : ℤ := if i = 0 then 1 else -1
theorem port_i (i : Fin 2) (l : List (Letter × Letter)) : (l.map fun x => dnL (sw i x)).sum = sg i * (l.map dnL).sum ∧ (l.map fun x => dpL (sw i x)).sum = (l.map dpL).sum := by
  have z : ∀ a b : ZMod 2, a - b = b - a := by decide
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih.1, ih.2]
    rcases f2 i with rfl | rfl
    · simp [sw, sg]
    · constructor
      · simp only [sw, sg, dnL, if_neg (show ¬ (1 : Fin 2) = 0 by decide), Prod.swap]; ring
      · simp only [sw, dpL, if_neg (show ¬ (1 : Fin 2) = 0 by decide), Prod.swap]; rw [z]
theorem sum_get {A B : Type*} [AddCommMonoid B] (l : List A) (g : A → B) : ∑ r : Fin l.length, g (l.get r) = (l.map g).sum := by
  rw [← List.sum_ofFn]; congr 1; exact List.ofFn_getElem_eq_map l g
theorem sum_aK {B : Type*} [AddCommMonoid B] (g : Letter × Letter → B) (i : Fin 2) (τ : TI (2 ^ D.J)) :
    ((∑ r : Fin (D.lets τ).length, {aK D Q s i ⟨τ, r⟩} : Multiset Action).map fun a => g (a.u.a, a.u.a')).sum = ((D.lets τ).map fun l => g (sw i l)).sum := by
  rw [map_sum']
  rw [← sum_get (D.lets τ) fun l => g (sw i l)]
  simp only [Multiset.map_singleton]
  have : ∀ (S : Finset (Fin (D.lets τ).length)) (f : Fin (D.lets τ).length → B), (∑ r ∈ S, ({f r} : Multiset B)).sum = ∑ r ∈ S, f r := fun S f => by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.sum_add, ih, Multiset.sum_singleton]
  rw [this]; rfl
/-- the port is standard -/
theorem std_int (h : Big Q) (hR : Rok Q lam) (hW : Wid Q D.J) (hT : Tim D Pal Q s) (hL : IsL D Q s L) (e : LE) (i : Fin 2) (k1 k2 : Fin (2 ^ D.J)) :
    StdLateral Pal (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k1, k2⟩ := by
  have hon := on_int (wm := wm) h hR hW hT hL e i k1 k2
  refine ⟨⟨sg i * D.fn e (k1, k2), D.bt e (k1, k2), decide (i = 0), ?_⟩, fun a ha => ?_⟩
  · have : List.Perm ((onTile (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k1, k2⟩).map fun a => (a.u.a, a.u.a')) ((D.lets (e, k1, k2)).map (sw i)) := by
      refine Multiset.coe_eq_coe.1 ?_
      rw [← Multiset.map_coe, hon, map_sum']
      simp only [Multiset.map_singleton]
      have e2 : ∀ (l : List (Letter × Letter)), ∑ r : Fin l.length, ({sw i (l.get r)} : Multiset (Letter × Letter)) = ((l.map (sw i) : List _) : Multiset _) := fun l => by
        rw [sum_get l fun x => ({sw i x} : Multiset (Letter × Letter))]
        induction l with
        | nil => rfl
        | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; rfl
      exact e2 _
    refine this.trans ?_
    unfold PD.lets
    rcases f2 i with rfl | rfl
    · have : sw 0 = id := by funext x; simp [sw]
      rw [this, List.map_id]; simp [sg]
    · have : sw 1 = Prod.swap := by funext x; simp [sw]
      rw [this]; have := swap_port (D.fn e (k1, k2)) (D.bt e (k1, k2)) true; simpa [sg] using this
  · have : a ∈ ((onTile (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k1, k2⟩ : List Action) : Multiset Action) := ha
    rw [hon, Multiset.mem_sum] at this
    obtain ⟨r, -, h1⟩ := this
    rw [Multiset.mem_singleton.1 h1]
    refine ⟨slot D ⟨(e, k1, k2), r⟩, hT.num _, ?_⟩
    rw [ch_pt, cv_c]
    exact ⟨hT.s1 ⟨(e, k1, k2), r⟩, hT.s2 ⟨(e, k1, k2), r⟩⟩
theorem flux_lat (P : Params) (B : Box) (r : Record) {T : Tile} (h : T.f.temporal = false) : flux P B r T = -(sumDn (onTile B r T) : ℝ) := by
  obtain ⟨f, j, a, b⟩ := T; cases f <;> simp [Face.temporal] at h <;> rfl
/-- **flux of the internal faces on every level** -/
theorem flux_int (P : Params) (h : Big Q) (hR : Rok Q lam) (hW : Wid Q D.J) (hT : Tim D Pal Q s) (hL : IsL D Q s L) {N : LE → ℕ → ℕ × ℕ → ℤ} (hN : ∀ e, Addv (N e))
    (hfn : ∀ e k, D.fn e k = N e D.J k) (e : LE) (i : Fin 2) {j : ℕ} (hj : j ≤ D.J) {k1 k2 : ℕ} (h1 : k1 < 2 ^ j) (h2 : k2 < 2 ^ j) :
    flux P (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, j, k1, k2⟩ = sg i * N e j (k1, k2) := by
  have A1 : Addv fun j (k : ℕ × ℕ) => flux P (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, j, k.1, k.2⟩ := fun j k => flux_kids (ch_lat h _) P _ _ j k
  have A2 : Addv fun j (k : ℕ × ℕ) => (sg i * N e j k : ℝ) := fun j k => by
    simp only; rw [hN e j k, ← Finset.mul_sum]; push_cast; rfl
  refine addv_ext A1 A2 (J := D.J) (fun k h1 h2 => ?_) j hj (k1, k2) h1 h2
  try simp only
  rw [flux_lat _ _ _ (Fc_lat _ _)]
  have := on_int (wm := wm) h hR hW hT hL e i ⟨k.1, h1⟩ ⟨k.2, h2⟩
  have e2 : sumDn (onTile (ch Q (cv e i)) (rc Q lam wm L (cv e i)) ⟨Fc e.1 i, D.J, k.1, k.2⟩) = -(sg i * N e D.J k) := by
    have g := congrArg (fun M : Multiset Action => (M.map fun a => dnL (a.u.a, a.u.a')).sum) this
    simp only at g
    rw [sum_aK dnL i, (port_i i _).1, Multiset.map_coe, Multiset.sum_coe] at g
    unfold PD.lets at g
    rw [port_dn, hfn] at g
    unfold sumDn; rw [mul_neg] at g; exact g
  rw [e2]; push_cast; ring
/-- count and parity of all new actions of a child -/
theorem new_sum {B : Type*} [AddCommGroup B] (h : Big Q) (hW : Wid Q D.J) (hT : Tim D Pal Q s) (hL : IsL D Q s L) (g : Letter × Letter → B) (F : LE → Fin 2 → B)
    (hF : ∀ e i, ∑ k : Fin (2 ^ D.J) × Fin (2 ^ D.J), ((D.lets (e, k)).map fun l => g (sw i l)).sum = F e i) (v : V8) :
    ((hv (ch Q v) L).map fun a => g (a.u.a, a.u.a')).sum = F (0, v.2.1, v.2.2) v.1 + F (1, v.1, v.2.2) v.2.1 := by
  classical
  have e1 : ((hv (ch Q v) L).map fun a => g (a.u.a, a.u.a')).sum = (((hv (ch Q v) L : List Action) : Multiset Action).map fun a => g (a.u.a, a.u.a')).sum := by rw [Multiset.map_coe, Multiset.sum_coe]
  have ms : ∀ {ι : Type} (S : Finset ι) (f : ι → Multiset Action), ((∑ i ∈ S, f i).map fun a => g (a.u.a, a.u.a')).sum = ∑ i ∈ S, ((f i).map fun a => g (a.u.a, a.u.a')).sum := fun S f => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
  have e2 : ∀ (κ : D.K), ((∑ i : Fin 2, if v = cv κ.1.1 i then ({aK D Q s i κ} : Multiset Action) else 0).map fun a => g (a.u.a, a.u.a')).sum = ∑ i : Fin 2, if v = cv κ.1.1 i then g (sw i (lt' D κ)) else 0 := fun κ => by
    rw [ms]; refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [Multiset.map_singleton, Multiset.sum_singleton]; rfl
    · rfl
  rw [e1, hv_new h hW hT hL, ms, Finset.sum_congr rfl fun κ _ => e2 κ, Fintype.sum_sigma, Fintype.sum_prod_type]
  have e3 : ∀ e : LE, ∑ k : Fin (2 ^ D.J) × Fin (2 ^ D.J), ∑ r : Fin (D.lets (e, k)).length, ∑ i : Fin 2, (if v = cv e i then g (sw i (lt' D ⟨(e, k), r⟩)) else 0) = ∑ i : Fin 2, if v = cv e i then F e i else 0 := fun e => by
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [← hF e i]; exact Finset.sum_congr rfl fun k _ => sum_get (D.lets (e, k)) fun l => g (sw i l)
    · simp
  refine (Finset.sum_congr rfl fun e _ => e3 e).trans ?_
  obtain ⟨a, b, c⟩ := v
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, cv]
  rcases f2 a with rfl | rfl <;> rcases f2 b with rfl | rfl <;> rcases f2 c with rfl | rfl <;> simp
end FH.QG
