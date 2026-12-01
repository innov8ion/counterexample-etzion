module

public import CounterexampleEtzion.Lemmas.CheckersSpec
public import CounterexampleEtzion.Lemmas.Codes
public import CounterexampleEtzion.Lemmas.Cert.Class

@[expose] public section

/-!
# Classification of binary four-dimensional spread sets

Every space of binary `4 × 4` matrices of dimension at least `4` whose nonzero members are
invertible is carried by a left-right equivalence onto one of the three representatives
(the classification cited in arXiv:2608.08478v2, Section 4, re-derived here from the
certificates of `Lemmas/Cert/Class.lean`).
-/

namespace CounterexampleEtzion

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Module

/-! ### Reading the certificates -/

theorem forall₂_exists_of_mem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, hab⟩
    · exact ih ha

theorem allZip_exists {α β : Type} {f : α → β → Bool} {l₁ : List α} {l₂ : List β}
    (h : allZip f l₁ l₂ = true) {a : α} (ha : a ∈ l₁) : ∃ b, f a b = true :=
  forall₂_exists_of_mem ((allZip_iff f l₁ l₂).1 h) ha

theorem inT0_iff (x : ℕ) :
    inT0 x = true ↔ IsUnit (toMat 4 4 x) ∧ IsUnit (toMat 4 4 x + 1) := by
  unfold inT0
  rw [Bool.and_eq_true, isInv_iff, isInv_iff, natXor_eq, toMat_xor, toMat_idMask]

theorem chunk_mem (base : ℕ) (L : List ℕ) (bn : List (ℕ × ℕ))
    (hL : (scanDesc inT0 base 4096).reverse = L) (hb : allZip bnormOk L bn = true) {x : ℕ}
    (h1 : base ≤ x) (h2 : x < base + 4096) (hx : inT0 x = true) :
    x ∈ L ∧ ∃ c, bnormOk x c = true := by
  have hm : x ∈ L := by
    rw [← hL, List.mem_reverse, mem_scanDesc]
    exact ⟨h1, h2, hx⟩
  exact ⟨hm, allZip_exists hb hm⟩

theorem T0_mem {x : ℕ} (hx : x < 65536) (h : inT0 x = true) :
    x ∈ Cert.T0 ∧ ∃ c, bnormOk x c = true := by
  have hk : x / 4096 < 16 := by omega
  have key : (∃ L, x ∈ L ∧ L ∈ [Cert.T0c0, Cert.T0c1, Cert.T0c2, Cert.T0c3, Cert.T0c4, Cert.T0c5,
      Cert.T0c6, Cert.T0c7, Cert.T0c8, Cert.T0c9, Cert.T0c10, Cert.T0c11, Cert.T0c12, Cert.T0c13,
      Cert.T0c14, Cert.T0c15]) ∧ ∃ c, bnormOk x c = true := by
    generalize hq : x / 4096 = k at hk
    have aux : ∀ {L : List ℕ} {P : Prop} {Ls : List (List ℕ)}, (x ∈ L ∧ P) → L ∈ Ls →
        (∃ L, x ∈ L ∧ L ∈ Ls) ∧ P := fun h hL => ⟨⟨_, h.1, hL⟩, h.2⟩
    interval_cases k <;> first
    | exact aux (chunk_mem _ _ _ Cert.T0c0_eq Cert.bn0_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c1_eq Cert.bn1_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c2_eq Cert.bn2_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c3_eq Cert.bn3_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c4_eq Cert.bn4_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c5_eq Cert.bn5_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c6_eq Cert.bn6_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c7_eq Cert.bn7_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c8_eq Cert.bn8_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c9_eq Cert.bn9_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c10_eq Cert.bn10_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c11_eq Cert.bn11_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c12_eq Cert.bn12_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c13_eq Cert.bn13_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c14_eq Cert.bn14_ok (by omega) (by omega) h) (by simp)
    | exact aux (chunk_mem _ _ _ Cert.T0c15_eq Cert.bn15_ok (by omega) (by omega) h) (by simp)
  refine ⟨?_, key.2⟩
  obtain ⟨L, hxL, hL⟩ := key.1
  unfold Cert.T0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  simp only [List.mem_append]
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> tauto

/-- Certified normal form of a matrix `x` with `x`, `x + 1` invertible. -/
theorem bnorm_exists {x : ℕ} (hx : x < 65536) (h : inT0 x = true) :
    ∃ j p, j < 5 ∧ isInv p = true ∧ mm p x = mm (canonB j) p := by
  obtain ⟨⟨j, p⟩, hc⟩ := (T0_mem hx h).2
  simp only [bnormOk, Bool.and_eq_true, eqN_iff, Nat.blt_eq] at hc
  exact ⟨j, p, hc.1.1, hc.1.2, hc.2⟩

/-- Every admissible `d` paired with `r` has a left-right certificate. -/
def PR (B r : ℕ) : Prop :=
  ∀ d, d < 65536 → inT0 d = true → inT0 (Nat.xor d B) = true → d ≠ r →
    inTB B (Nat.xor r d) = true → ∃ c, lrOk B r d c = true

/-- The certificate data for one canonical `B`. -/
def ClassData (B : ℕ) : Prop :=
  ∃ (TB reps r0 r1 r2 r3 : List ℕ) (cn : List (ℕ × ℕ))
    (p0 p1 p2 p3 : List (List (ℕ × ℕ × ℕ × ℕ))),
    Cert.T0.filter (fun X => inT0 (Nat.xor X B)) = TB ∧
    allZip (cnormOk B reps) TB cn = true ∧
    reps = r0 ++ r1 ++ r2 ++ r3 ∧
    allZip (pairsOk B TB) r0 p0 = true ∧ allZip (pairsOk B TB) r1 p1 = true ∧
    allZip (pairsOk B TB) r2 p2 = true ∧ allZip (pairsOk B TB) r3 p3 = true

theorem classData {j : ℕ} (hj : j < 5) : ClassData (canonB j) := by
  interval_cases j
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, Cert.TB0_eq, Cert.cn0_ok, Cert.reps0_eq,
      Cert.pr0_0_ok, Cert.pr0_1_ok,
      Cert.pr0_2_ok, Cert.pr0_3_ok⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, Cert.TB1_eq, Cert.cn1_ok, Cert.reps1_eq,
      Cert.pr1_0_ok, Cert.pr1_1_ok,
      Cert.pr1_2_ok, Cert.pr1_3_ok⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, Cert.TB2_eq, Cert.cn2_ok, Cert.reps2_eq,
      Cert.pr2_0_ok, Cert.pr2_1_ok,
      Cert.pr2_2_ok, Cert.pr2_3_ok⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, Cert.TB3_eq, Cert.cn3_ok, Cert.reps3_eq,
      Cert.pr3_0_ok, Cert.pr3_1_ok,
      Cert.pr3_2_ok, Cert.pr3_3_ok⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, Cert.TB4_eq, Cert.cn4_ok, Cert.reps4_eq,
      Cert.pr4_0_ok, Cert.pr4_1_ok,
      Cert.pr4_2_ok, Cert.pr4_3_ok⟩

theorem cnorm_exists {B : ℕ} (hB : ClassData B) {x : ℕ} (hx : x < 65536) (h0 : inT0 x = true)
    (h1 : inT0 (Nat.xor x B) = true) :
    ∃ q r, isInv q = true ∧ mm q B = mm B q ∧ mm q x = mm r q ∧ PR B r := by
  obtain ⟨TB, reps, r0, r1, r2, r3, cn, p0, p1, p2, p3, hTB, hcn, hreps, h0', h1', h2', h3'⟩ := hB
  have hmem : ∀ {y : ℕ}, y < 65536 → inT0 y = true → inT0 (Nat.xor y B) = true → y ∈ TB := by
    intro y hy hy0 hy1
    rw [← hTB, List.mem_filter]
    exact ⟨(T0_mem hy hy0).1, hy1⟩
  obtain ⟨⟨q, r⟩, hc⟩ := allZip_exists hcn (hmem hx h0 h1)
  simp only [cnormOk, Bool.and_eq_true, eqN_iff, memN_iff] at hc
  refine ⟨q, r, hc.1.1.1, hc.1.1.2, hc.1.2, ?_⟩
  intro d hd hd0 hd1 hne hTBd
  have hr : r ∈ r0 ∨ r ∈ r1 ∨ r ∈ r2 ∨ r ∈ r3 := by
    have := hc.2
    rw [hreps] at this
    simp only [List.mem_append] at this
    tauto
  have hpairs : ∃ certs, pairsOk B TB r certs = true := by
    rcases hr with hr | hr | hr | hr
    · exact allZip_exists h0' hr
    · exact allZip_exists h1' hr
    · exact allZip_exists h2' hr
    · exact allZip_exists h3' hr
  obtain ⟨certs, hcerts⟩ := hpairs
  unfold pairsOk at hcerts
  refine allZip_exists hcerts ?_
  rw [List.mem_filter]
  refine ⟨hmem hd hd0 hd1, ?_⟩
  rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, eqN_iff]
  exact ⟨hne, hTBd⟩

/-! ### Left-right maps and subspaces -/

/-- The map `X ↦ U * X * V`. -/
def lrMap (U V : Mat4) : Mat4 →ₗ[ZMod 2] Mat4 where
  toFun X := U * X * V
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by simp

theorem lrMap_apply (U V X : Mat4) : lrMap U V X = U * X * V := rfl

theorem lrMap_injective {U V : Mat4} (hU : IsUnit U) (hV : IsUnit V) :
    Function.Injective (lrMap U V) := by
  obtain ⟨u, rfl⟩ := hU
  obtain ⟨v, rfl⟩ := hV
  intro X Y h
  simp only [lrMap_apply] at h
  have := congrArg (fun Z : Mat4 => ↑u⁻¹ * Z * ↑v⁻¹) h
  simpa [mul_assoc] using this

/-- The conclusion of the classification. -/
def Good (S : Submodule (ZMod 2) Mat4) : Prop :=
  ∃ P Q : Mat4, IsUnit P ∧ IsUnit Q ∧ ∃ k, k < 3 ∧
    ∀ s ∈ spreadBasis k, ∃ X ∈ S, P * X * Q = toMat 4 4 s

/-- The hypotheses of the classification. -/
def Spread (S : Submodule (ZMod 2) Mat4) : Prop :=
  4 ≤ Module.finrank (ZMod 2) S ∧ ∀ A ∈ S, A ≠ 0 → IsUnit A

theorem Spread.map {S : Submodule (ZMod 2) Mat4} (h : Spread S) {U V : Mat4} (hU : IsUnit U)
    (hV : IsUnit V) : Spread (S.map (lrMap U V)) := by
  refine ⟨?_, ?_⟩
  · rw [← (Submodule.equivMapOfInjective _ (lrMap_injective hU hV) S).finrank_eq]
    exact h.1
  · rintro _ ⟨X, hX, rfl⟩ hne
    have hX0 : X ≠ 0 := by
      rintro rfl
      exact hne (map_zero _)
    exact (hU.mul (h.2 X hX hX0)).mul hV

theorem Good.of_map {S : Submodule (ZMod 2) Mat4} {U V : Mat4} (hU : IsUnit U) (hV : IsUnit V)
    (h : Good (S.map (lrMap U V))) : Good S := by
  obtain ⟨P, Q, hP, hQ, k, hk, H⟩ := h
  refine ⟨P * U, V * Q, hP.mul hU, hV.mul hQ, k, hk, fun s hs => ?_⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, e⟩ := H s hs
  refine ⟨Y, hY, ?_⟩
  rw [← e, lrMap_apply]
  simp only [mul_assoc]

theorem exists_not_mem (S T : Submodule (ZMod 2) Mat4)
    (h : Module.finrank (ZMod 2) T < Module.finrank (ZMod 2) S) : ∃ x ∈ S, x ∉ T := by
  by_contra hc
  push Not at hc
  exact absurd (Submodule.finrank_mono hc) (not_le.2 h)

theorem finrank_span_singleton_le' (x : Mat4) :
    Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {x}) ≤ 1 := by
  by_cases hx : x = 0
  · subst hx
    rw [Submodule.span_zero_singleton, finrank_bot]
    exact Nat.zero_le 1
  · exact (finrank_span_singleton hx).le

theorem finrank_sup_span_le (T : Submodule (ZMod 2) Mat4) (x : Mat4) :
    Module.finrank (ZMod 2) ↥(T ⊔ Submodule.span (ZMod 2) {x}) ≤ Module.finrank (ZMod 2) T + 1 :=
  (Submodule.finrank_add_le_finrank_add_finrank T _).trans
    (Nat.add_le_add_left (finrank_span_singleton_le' x) _)

theorem finrank_sup_span_ge {T : Submodule (ZMod 2) Mat4} {x : Mat4} (hx : x ∉ T) {n : ℕ}
    (hn : n ≤ Module.finrank (ZMod 2) T) :
    n + 1 ≤ Module.finrank (ZMod 2) ↥(T ⊔ Submodule.span (ZMod 2) {x}) := by
  have hlt : T < T ⊔ Submodule.span (ZMod 2) {x} :=
    lt_of_le_not_ge le_sup_left fun hle =>
      hx (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

theorem Spread.isUnit_add {S T : Submodule (ZMod 2) Mat4} (h : Spread S) (hT : T ≤ S) {x : Mat4}
    (hx : x ∈ S) (hxT : x ∉ T) {t : Mat4} (ht : t ∈ T) : IsUnit (x + t) := by
  refine h.2 _ (S.add_mem hx (hT ht)) fun e => hxT ?_
  rw [CharTwo.add_eq_zero] at e
  rwa [e]

theorem ofMat4_lt (M : Mat4) : ofMat M < 65536 := by
  have := ofMat_lt M
  norm_num at this
  exact this

theorem spreadBasis_length (k : ℕ) : (spreadBasis k).length = 4 := by
  rcases k with _ | _ | k <;> rfl

/-! ### The three normalization steps -/

theorem class3 {S : Submodule (ZMod 2) Mat4} (h : Spread S) {b r : ℕ} (hPR : PR b r)
    (h1 : (1 : Mat4) ∈ S) (hB : toMat 4 4 b ∈ S) (hR : toMat 4 4 r ∈ S)
    (hBout : toMat 4 4 b ∉ Submodule.span (ZMod 2) {(1 : Mat4)})
    (hRout : toMat 4 4 r ∉
      Submodule.span (ZMod 2) {(1 : Mat4)} ⊔ Submodule.span (ZMod 2) {toMat 4 4 b}) :
    Good S := by
  generalize hBc : toMat 4 4 b = Bc at *
  generalize hRc : toMat 4 4 r = R at *
  have s1 : Submodule.span (ZMod 2) {(1 : Mat4)} ≤ S :=
    (Submodule.span_singleton_le_iff_mem _ _).2 h1
  have sB : Submodule.span (ZMod 2) {Bc} ≤ S := (Submodule.span_singleton_le_iff_mem _ _).2 hB
  have sR : Submodule.span (ZMod 2) {R} ≤ S := (Submodule.span_singleton_le_iff_mem _ _).2 hR
  obtain ⟨D, hDS, hDT⟩ := exists_not_mem S
    (Submodule.span (ZMod 2) {(1 : Mat4)} ⊔ Submodule.span (ZMod 2) {Bc} ⊔
      Submodule.span (ZMod 2) {R}) (by
    have a1 := finrank_span_singleton_le' (1 : Mat4)
    have a2 := finrank_sup_span_le (Submodule.span (ZMod 2) {(1 : Mat4)}) Bc
    have a3 := finrank_sup_span_le
      (Submodule.span (ZMod 2) {(1 : Mat4)} ⊔ Submodule.span (ZMod 2) {Bc}) R
    have := h.1
    omega)
  have hT3S : Submodule.span (ZMod 2) {(1 : Mat4)} ⊔ Submodule.span (ZMod 2) {Bc} ⊔
      Submodule.span (ZMod 2) {R} ≤ S := sup_le (sup_le s1 sB) sR
  have key := fun (t : Mat4) ht => h.isUnit_add hT3S hDS hDT (t := t) ht
  have m1 : (1 : Mat4) ∈ Submodule.span (ZMod 2) {(1 : Mat4)} ⊔ Submodule.span (ZMod 2) {Bc} ⊔
      Submodule.span (ZMod 2) {R} :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have mB : Bc ∈ Submodule.span (ZMod 2) {(1 : Mat4)} ⊔ Submodule.span (ZMod 2) {Bc} ⊔
      Submodule.span (ZMod 2) {R} :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have mR : R ∈ Submodule.span (ZMod 2) {(1 : Mat4)} ⊔ Submodule.span (ZMod 2) {Bc} ⊔
      Submodule.span (ZMod 2) {R} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hd : toMat 4 4 (ofMat D) = D := toMat_ofMat D
  have u0 : IsUnit D := by simpa using key 0 (Submodule.zero_mem _)
  have i0 : inT0 (ofMat D) = true := by
    rw [inT0_iff, hd]
    exact ⟨u0, key 1 m1⟩
  have i1 : inT0 (Nat.xor (ofMat D) b) = true := by
    rw [inT0_iff, natXor_eq, toMat_xor, hd, hBc, add_assoc]
    exact ⟨key Bc mB, key _ (add_mem mB m1)⟩
  have hne : ofMat D ≠ r := by
    intro e
    rw [e, hRc] at hd
    exact hDT (hd ▸ mR)
  have i2 : inTB b (Nat.xor r (ofMat D)) = true := by
    unfold inTB
    rw [Bool.and_eq_true, inT0_iff, inT0_iff]
    simp only [natXor_eq, toMat_xor, hd, hBc, hRc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · convert key R mR using 1
      abel
    · convert key (R + 1) (add_mem mR m1) using 1
      abel
    · convert key (R + Bc) (add_mem mR mB) using 1
      abel
    · convert key (R + Bc + 1) (add_mem (add_mem mR mB) m1) using 1
      abel
  obtain ⟨⟨d', p, q, k⟩, hc⟩ := hPR (ofMat D) (ofMat4_lt D) i0 i1 hne i2
  simp only [lrOk, Bool.and_eq_true, eqN_iff, isInv_iff, Nat.blt_eq, inS, inSpan_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hdd, hp⟩, hq⟩, hk⟩, ⟨c1, e1⟩⟩, ⟨c2, e2⟩⟩, ⟨c3, e3⟩⟩, ⟨c4, e4⟩⟩ := hc
  subst hdd
  have hin : ∀ c, toMat 4 4 (xorSel (spreadBasis k) c) ∈
      Submodule.span (ZMod 2) {y | y ∈ (spreadBasis k).map (toMat 4 4)} := fun c => by
    rw [toMat_xorSel]
    exact selSum_mem (fun x hx => Submodule.subset_span hx) c
  have f1 : lrMap (toMat 4 4 p) (toMat 4 4 q) 1 ∈
      Submodule.span (ZMod 2) {y | y ∈ (spreadBasis k).map (toMat 4 4)} := by
    have := hin c1
    rw [← e1, toMat_mm] at this
    simpa [lrMap_apply] using this
  have fB : lrMap (toMat 4 4 p) (toMat 4 4 q) Bc ∈
      Submodule.span (ZMod 2) {y | y ∈ (spreadBasis k).map (toMat 4 4)} := by
    have := hin c2
    rwa [← e2, toMat_mm, toMat_mm, hBc] at this
  have fR : lrMap (toMat 4 4 p) (toMat 4 4 q) R ∈
      Submodule.span (ZMod 2) {y | y ∈ (spreadBasis k).map (toMat 4 4)} := by
    have := hin c3
    rwa [← e3, toMat_mm, toMat_mm, hRc] at this
  have fD : lrMap (toMat 4 4 p) (toMat 4 4 q) D ∈
      Submodule.span (ZMod 2) {y | y ∈ (spreadBasis k).map (toMat 4 4)} := by
    have := hin c4
    rwa [← e4, toMat_mm, toMat_mm, hd] at this
  have hW4 : 4 ≤ Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {(1 : Mat4)} ⊔
      Submodule.span (ZMod 2) {Bc} ⊔ Submodule.span (ZMod 2) {R} ⊔ Submodule.span (ZMod 2) {D}) := by
    have a1 : 1 ≤ Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {(1 : Mat4)}) :=
      (finrank_span_singleton (K := ZMod 2) (one_ne_zero (α := Mat4))).ge
    exact finrank_sup_span_ge hDT (finrank_sup_span_ge hRout (finrank_sup_span_ge hBout a1))
  have hWle : (Submodule.span (ZMod 2) {(1 : Mat4)} ⊔
      Submodule.span (ZMod 2) {Bc} ⊔ Submodule.span (ZMod 2) {R} ⊔
      Submodule.span (ZMod 2) {D}).map (lrMap (toMat 4 4 p) (toMat 4 4 q)) ≤
      Submodule.span (ZMod 2) {y | y ∈ (spreadBasis k).map (toMat 4 4)} := by
    rw [Submodule.map_le_iff_le_comap]
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;>
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
    exacts [f1, fB, fR, fD]
  have hSk : Module.finrank (ZMod 2)
      ↥(Submodule.span (ZMod 2) {y | y ∈ (spreadBasis k).map (toMat 4 4)}) ≤ 4 := by
    classical
    rw [← List.coe_toFinset]
    refine (finrank_span_finset_le_card _).trans ((List.toFinset_card_le _).trans ?_)
    rw [List.length_map, spreadBasis_length]
  have hfr := (Submodule.equivMapOfInjective _ (lrMap_injective hp hq)
    (Submodule.span (ZMod 2) {(1 : Mat4)} ⊔
      Submodule.span (ZMod 2) {Bc} ⊔ Submodule.span (ZMod 2) {R} ⊔
      Submodule.span (ZMod 2) {D})).finrank_eq
  have heq := Submodule.eq_of_le_of_finrank_le hWle (hSk.trans (hW4.trans hfr.le))
  refine ⟨toMat 4 4 p, toMat 4 4 q, hp, hq, k, hk, fun s hs => ?_⟩
  have hs' : toMat 4 4 s ∈ Submodule.span (ZMod 2) {y | y ∈ (spreadBasis k).map (toMat 4 4)} :=
    Submodule.subset_span (List.mem_map_of_mem hs)
  rw [← heq] at hs'
  obtain ⟨X, hX, e⟩ := hs'
  exact ⟨X, sup_le hT3S ((Submodule.span_singleton_le_iff_mem _ _).2 hDS) hX, e⟩

theorem inT0_canonB {j : ℕ} (hj : j < 5) : inT0 (canonB j) = true := by
  interval_cases j <;> decide +kernel

theorem class2 {S : Submodule (ZMod 2) Mat4} (h : Spread S) {j : ℕ} (hj : j < 5)
    (h1 : (1 : Mat4) ∈ S) (hB : toMat 4 4 (canonB j) ∈ S) : Good S := by
  have hcan := (inT0_iff _).1 (inT0_canonB hj)
  have hBout : toMat 4 4 (canonB j) ∉ Submodule.span (ZMod 2) {(1 : Mat4)} := by
    intro hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
    have ha' : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases ha' a with rfl | rfl
    · rw [zero_smul] at ha
      rw [← ha] at hcan
      exact not_isUnit_zero hcan.1
    · rw [one_smul] at ha
      rw [← ha, CharTwo.add_self_eq_zero] at hcan
      exact not_isUnit_zero hcan.2
  have s1 : Submodule.span (ZMod 2) {(1 : Mat4)} ≤ S :=
    (Submodule.span_singleton_le_iff_mem _ _).2 h1
  have sB : Submodule.span (ZMod 2) {toMat 4 4 (canonB j)} ≤ S :=
    (Submodule.span_singleton_le_iff_mem _ _).2 hB
  obtain ⟨C, hCS, hCT⟩ := exists_not_mem S
    (Submodule.span (ZMod 2) {(1 : Mat4)} ⊔ Submodule.span (ZMod 2) {toMat 4 4 (canonB j)}) (by
    have a1 := finrank_span_singleton_le' (1 : Mat4)
    have a2 := finrank_sup_span_le (Submodule.span (ZMod 2) {(1 : Mat4)}) (toMat 4 4 (canonB j))
    have := h.1
    omega)
  have key := fun (t : Mat4) ht => h.isUnit_add (sup_le s1 sB) hCS hCT (t := t) ht
  have m1 : (1 : Mat4) ∈ Submodule.span (ZMod 2) {(1 : Mat4)} ⊔
      Submodule.span (ZMod 2) {toMat 4 4 (canonB j)} :=
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have mB : toMat 4 4 (canonB j) ∈ Submodule.span (ZMod 2) {(1 : Mat4)} ⊔
      Submodule.span (ZMod 2) {toMat 4 4 (canonB j)} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hc : toMat 4 4 (ofMat C) = C := toMat_ofMat C
  have u0 : IsUnit C := by simpa using key 0 (Submodule.zero_mem _)
  have i0 : inT0 (ofMat C) = true := by
    rw [inT0_iff, hc]
    exact ⟨u0, key 1 m1⟩
  have i1 : inT0 (Nat.xor (ofMat C) (canonB j)) = true := by
    rw [inT0_iff, natXor_eq, toMat_xor, hc, add_assoc]
    exact ⟨key _ mB, key _ (add_mem mB m1)⟩
  obtain ⟨q, r, hq, e1, e2, hPR⟩ := cnorm_exists (classData hj) (ofMat4_lt C) i0 i1
  obtain ⟨u, hu⟩ := (isInv_iff q).1 hq
  have E1 : (u : Mat4) * toMat 4 4 (canonB j) = toMat 4 4 (canonB j) * u := by
    have := congrArg (toMat 4 4) e1
    rwa [toMat_mm, toMat_mm, ← hu] at this
  have E2 : (u : Mat4) * C = toMat 4 4 r * u := by
    have := congrArg (toMat 4 4) e2
    rwa [toMat_mm, toMat_mm, hc, ← hu] at this
  refine Good.of_map u.isUnit u⁻¹.isUnit
    (class3 (h.map u.isUnit u⁻¹.isUnit) hPR ⟨1, h1, ?_⟩ ⟨_, hB, ?_⟩ ⟨C, hCS, ?_⟩ hBout ?_)
  · simp [lrMap_apply]
  · rw [lrMap_apply, E1, mul_assoc, Units.mul_inv, mul_one]
  · rw [lrMap_apply, E2, mul_assoc, Units.mul_inv, mul_one]
  · intro hm
    have hfix : Submodule.span (ZMod 2) {(1 : Mat4)} ⊔
        Submodule.span (ZMod 2) {toMat 4 4 (canonB j)} ≤
        LinearMap.eqLocus (lrMap (↑u⁻¹ : Mat4) u) LinearMap.id := by
      refine sup_le ?_ ?_ <;>
        rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_eqLocus, lrMap_apply,
          LinearMap.id_apply]
      · simp
      · rw [mul_assoc, ← E1, ← mul_assoc, Units.inv_mul, one_mul]
    have hR := hfix hm
    rw [LinearMap.mem_eqLocus, lrMap_apply, LinearMap.id_apply, mul_assoc, ← E2, ← mul_assoc,
      Units.inv_mul, one_mul] at hR
    exact hCT (hR ▸ hm)

theorem class1 {S : Submodule (ZMod 2) Mat4} (h : Spread S) (h1 : (1 : Mat4) ∈ S) : Good S := by
  have s1 : Submodule.span (ZMod 2) {(1 : Mat4)} ≤ S :=
    (Submodule.span_singleton_le_iff_mem _ _).2 h1
  obtain ⟨B, hBS, hBT⟩ := exists_not_mem S (Submodule.span (ZMod 2) {(1 : Mat4)}) (by
    have a1 := finrank_span_singleton_le' (1 : Mat4)
    have := h.1
    omega)
  have key := fun (t : Mat4) ht => h.isUnit_add s1 hBS hBT (t := t) ht
  have hb : toMat 4 4 (ofMat B) = B := toMat_ofMat B
  have u0 : IsUnit B := by simpa using key 0 (Submodule.zero_mem _)
  have i0 : inT0 (ofMat B) = true := by
    rw [inT0_iff, hb]
    exact ⟨u0, key 1 (Submodule.mem_span_singleton_self _)⟩
  obtain ⟨j, p, hj, hp, e⟩ := bnorm_exists (ofMat4_lt B) i0
  obtain ⟨u, hu⟩ := (isInv_iff p).1 hp
  have E : (u : Mat4) * B = toMat 4 4 (canonB j) * u := by
    have := congrArg (toMat 4 4) e
    rwa [toMat_mm, toMat_mm, hb, ← hu] at this
  refine Good.of_map u.isUnit u⁻¹.isUnit
    (class2 (h.map u.isUnit u⁻¹.isUnit) hj ⟨1, h1, ?_⟩ ⟨B, hBS, ?_⟩)
  · simp [lrMap_apply]
  · rw [lrMap_apply, E, mul_assoc, Units.mul_inv, mul_one]

theorem spread_classification (S : Submodule (ZMod 2) Mat4)
    (hdim : 4 ≤ Module.finrank (ZMod 2) S) (hinv : ∀ A ∈ S, A ≠ 0 → IsUnit A) :
    ∃ P Q : Mat4, IsUnit P ∧ IsUnit Q ∧ ∃ k, k < 3 ∧
      ∀ s ∈ spreadBasis k, ∃ X ∈ S, P * X * Q = toMat 4 4 s := by
  have h : Spread S := ⟨hdim, hinv⟩
  obtain ⟨A0, hA, hA0⟩ := exists_not_mem S ⊥ (by
    rw [finrank_bot]
    omega)
  obtain ⟨u, hu⟩ := hinv A0 hA (by simpa using hA0)
  exact Good.of_map u⁻¹.isUnit isUnit_one
    (class1 (h.map u⁻¹.isUnit isUnit_one)
      ⟨A0, hA, by rw [lrMap_apply, ← hu, Units.inv_mul, mul_one]⟩)

end CounterexampleEtzion
