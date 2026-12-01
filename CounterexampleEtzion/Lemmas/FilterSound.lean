module

public import CounterexampleEtzion.Lemmas.CheckersSpec
public import CounterexampleEtzion.Lemmas.Codes

@[expose] public section

/-!
# Soundness of the good-functional filter

Fix codewords `Xs` of a code whose bottom blocks are the matrices `Ub`. The two tail entries of
`selSum Xs c` are linear in the selector `c`, with masks `tailMask 4 Xs` and `tailMask 5 Xs`.
Each of the three nonzero combinations of these functionals vanishes on none of the planes
of a valid table (arXiv:2608.08478v2, Lemma 5, in the form used here).
-/

namespace CounterexampleEtzion

open Matrix

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The mask of the functional `c ↦ (selSum Xs c) 0 j`: bit `a` is entry `(0, j)` of `Xs[a]`. -/
def tailMask (j : Fin 6) : List Mat56 → ℕ
  | [] => 0
  | X :: Xs => (X 0 j).val + 2 * tailMask j Xs

theorem tailMask_lt (j : Fin 6) (Xs : List Mat56) : tailMask j Xs < 2 ^ Xs.length := by
  induction Xs with
  | nil => simp [tailMask]
  | cons X Xs ih =>
    have h := ZMod.val_lt (X 0 j)
    simp only [tailMask, List.length_cons, pow_succ]
    omega

/-- Lists of witnesses exist. -/
theorem exists_forall₂_of_forall_mem {α β : Type*} {P : α → β → Prop} {l : List β}
    (h : ∀ b ∈ l, ∃ a, P a b) : ∃ as : List α, List.Forall₂ P as l := by
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons b bs ih =>
    obtain ⟨a, ha⟩ := h b (by simp)
    obtain ⟨as, has⟩ := ih fun b' hb' => h b' (by simp [hb'])
    exact ⟨a :: as, List.Forall₂.cons ha has⟩

theorem selSum_tail_aux (j : Fin 6) (Xs : List Mat56) (c n : ℕ) (hn : Xs.length ≤ n) :
    selSum Xs c 0 j = ∑ i ∈ Finset.range n, bitF (tailMask j Xs &&& c) i := by
  induction Xs generalizing c n with
  | nil => simp [selSum, tailMask, bitF_zero]
  | cons X Xs ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [Finset.sum_range_succ']
    have hv := ZMod.val_lt (X 0 j)
    have hdiv : ((X 0 j).val + 2 * tailMask j Xs) / 2 = tailMask j Xs := by omega
    have hsucc : ∀ i, bitF (tailMask j (X :: Xs) &&& c) (i + 1)
        = bitF (tailMask j Xs &&& (c / 2)) i := by
      intro i
      have e : ((X 0 j).val + 2 * tailMask j Xs &&& c).testBit (i + 1)
          = (tailMask j Xs &&& c / 2).testBit i := by
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, hdiv]
      simp only [bitF, tailMask, e]
    have h0 : bitF (tailMask j (X :: Xs) &&& c) 0 = (if c.testBit 0 then X else 0) 0 j := by
      simp only [bitF, tailMask, Nat.testBit_and]
      have hm : ((X 0 j).val + 2 * tailMask j Xs).testBit 0 = decide (X 0 j = 1) := by
        rw [Nat.testBit_zero]
        have : ((X 0 j).val + 2 * tailMask j Xs) % 2 = (X 0 j).val := by omega
        rw [this]
        generalize X 0 j = a
        revert a
        decide
      rw [hm]
      cases c.testBit 0
      · simp
      · simp only [Bool.and_true, ite_true, decide_eq_true_eq]
        generalize X 0 j = a
        revert a
        decide
    simp only [hsucc, h0, selSum, Matrix.add_apply]
    rw [ih (c / 2) n (by simpa using hn), add_comm]

/-- The tail entries of a selected sum of codewords. -/
theorem selSum_tail (j : Fin 6) (Xs : List Mat56) (hlen : Xs.length ≤ 16) (c : ℕ) :
    selSum Xs c 0 j = ((par16 (tailMask j Xs &&& c) : ℕ) : ZMod 2) := by
  rw [par16_cast, selSum_tail_aux j Xs c 16 hlen,
    Fin.sum_univ_eq_sum_range (fun i => bitF (tailMask j Xs &&& c) i) 16]

/-- The bottom block of a selected sum of codewords. -/
theorem bottom_selSum {Xs : List Mat56} {Ub : List ℕ}
    (h : List.Forall₂ (fun X u => bottom X = toMat 4 4 u) Xs Ub) (c : ℕ) :
    bottom (selSum Xs c) = toMat 4 4 (xorSel Ub c) := by
  rw [map_selSum, toMat_xorSel]
  congr 1
  induction h with
  | nil => rfl
  | cons h _ ih => simp [h, ih]

theorem xorSel_zero (l : List ℕ) : xorSel l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons b bs ih => rw [xorSel_cons]; simp [ih]

theorem xorSel_xor (l : List ℕ) (c d : ℕ) : xorSel l (c ^^^ d) = xorSel l c ^^^ xorSel l d := by
  induction l generalizing c d with
  | nil => simp [xorSel]
  | cons b bs ih =>
    simp only [xorSel_cons, Nat.testBit_xor, Nat.xor_div_two, ih]
    apply Nat.eq_of_testBit_eq
    intro i
    cases c.testBit 0 <;> cases d.testBit 0 <;> simp [Nat.testBit_xor] <;>
      cases b.testBit i <;> cases (xorSel bs (c / 2)).testBit i <;>
      cases (xorSel bs (d / 2)).testBit i <;> rfl

theorem xorSel_xorSel (Ub L : List ℕ) (s : ℕ) :
    xorSel Ub (xorSel L s) = xorSel (L.map (xorSel Ub)) s := by
  induction L generalizing s with
  | nil => simp [xorSel, xorSel_zero]
  | cons v L ih =>
    rw [List.map_cons, xorSel_cons, xorSel_cons, xorSel_xor, ih]
    split <;> simp [xorSel_zero]

theorem addFun_xorSel {g : ℕ → ZMod 2} (hg : ∀ c d, g (c ^^^ d) = g c + g d) (L : List ℕ)
    (h : ∀ v ∈ L, g v = 0) (s : ℕ) : g (xorSel L s) = 0 := by
  have h0 : g 0 = 0 := by
    have := hg 0 0
    simpa using this
  induction L generalizing s with
  | nil => simpa [xorSel] using h0
  | cons v L ih =>
    rw [xorSel_cons, hg, ih (fun w hw => h w (by simp [hw])), add_zero]
    split
    · exact h v (by simp)
    · exact h0

theorem kills_xorSel {L : List ℕ} {n : Fin 4 → ZMod 2}
    (h : ∀ a ∈ L, toMat 4 4 a *ᵥ n = 0) (s : ℕ) : toMat 4 4 (xorSel L s) *ᵥ n = 0 := by
  induction L generalizing s with
  | nil => simp [xorSel, toMat_zero]
  | cons a L ih =>
    rw [xorSel_cons, toMat_xor, Matrix.add_mulVec, ih (fun w hw => h w (by simp [hw])), add_zero]
    split
    · exact h a (by simp)
    · simp [toMat_zero]

theorem forall_mem_of_forall₂ {α β : Type*} {P : α → Prop} {Q : α → β → Prop} {l₁ : List α}
    {l₂ : List β} (h : List.Forall₂ (fun a b => P a ∧ Q a b) l₁ l₂) : ∀ a ∈ l₁, P a := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact ih a ha

theorem par16_and_xor (p c d : ℕ) : ((par16 (p &&& (c ^^^ d)) : ℕ) : ZMod 2)
    = ((par16 (p &&& c) : ℕ) : ZMod 2) + ((par16 (p &&& d) : ℕ) : ZMod 2) := by
  simp only [par16_cast, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bitF, Nat.testBit_and, Nat.testBit_xor]
  cases p.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> decide

theorem mem_goodUpTo (V : List VEntry) (n x : ℕ) :
    x ∈ goodUpTo V n ↔ 1 ≤ x ∧ x ≤ n ∧ good V x = true := by
  induction n with
  | zero => simp [goodUpTo]; omega
  | succ n ih =>
    unfold goodUpTo
    cases h : good V (n + 1)
    · simp only [Bool.cond_false, ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        rcases Nat.lt_or_ge x (n + 1) with h' | h'
        · omega
        · have : x = n + 1 := by omega
          rw [this, h] at h3
          exact absurd h3 (by simp)
    · simp only [Bool.cond_true, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨by omega, le_rfl, h⟩
        · exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_ge x (n + 1) with h' | h'
        · exact Or.inr ⟨h1, by omega, h3⟩
        · exact Or.inl (by omega)

/-- No functional that is compatible with the tail vanishes on a whole entry. -/
theorem entry_core {Ub : List ℕ} (hUb : ∀ u ∈ Ub, u < 2 ^ 16)
    {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) {Xs : List Mat56}
    (hXs : List.Forall₂ (fun X u => X ∈ C ∧ bottom X = toMat 4 4 u) Xs Ub)
    {e : VEntry} (he : e.ok Ub = true) (g ψ : ℕ → ZMod 2)
    (hg : ∀ c d, g (c ^^^ d) = g c + g d) (hψ : ∀ c d, ψ (c ^^^ d) = ψ c + ψ d)
    (hgψ : ∀ c, g c = 0 → ψ c = 0 → selSum Xs c 0 4 = 0 ∧ selSum Xs c 0 5 = 0)
    (h1 : g e.v1 = 0) (h2 : g e.v2 = 0) (h3 : g e.v3 = 0) (h4 : g e.v4 = 0) : False := by
  simp only [VEntry.ok, Bool.and_eq_true, nz_iff, kills_iff, inv4_iff, Nat.blt_eq,
    Bool.not_eq_true'] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hn2⟩, hne⟩, hl1⟩, hl2⟩, k11⟩, k12⟩, k21⟩, k22⟩, k31⟩, k32⟩, k41⟩,
    k42⟩, hinv⟩ := he
  have hne' : e.n1 ≠ e.n2 := by
    intro h
    rw [(eqN_iff _ _).2 h] at hne
    exact absurd hne (by simp)
  let L : List ℕ := [e.v1, e.v2, e.v3, e.v4]
  let T1 : ℕ → ZMod 2 := fun c => top (selSum Xs c) ⬝ᵥ toVec 4 e.n1
  let T2 : ℕ → ZMod 2 := fun c => top (selSum Xs c) ⬝ᵥ toVec 4 e.n2
  have hT1 : ∀ c d, T1 (c ^^^ d) = T1 c + T1 d := fun c d => by
    simp only [T1, selSum_xor, map_add, add_dotProduct]
  have hT2 : ∀ c d, T2 (c ^^^ d) = T2 c + T2 d := fun c d => by
    simp only [T2, selSum_xor, map_add, add_dotProduct]
  let f : Fin 16 → ZMod 2 × ZMod 2 × ZMod 2 :=
    fun s => (T1 (xorSel L s), T2 (xorSel L s), ψ (xorSel L s))
  obtain ⟨s, s', hss, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  simp only [f, Prod.mk.injEq] at hf
  obtain ⟨e1, e2, e3⟩ := hf
  have ht16 : (s : ℕ) ^^^ (s' : ℕ) < 16 := Nat.xor_lt_two_pow (n := 4) s.isLt s'.isLt
  have ht0 : (s : ℕ) ^^^ (s' : ℕ) ≠ 0 := by
    intro h
    exact hss (Fin.ext (Nat.xor_eq_zero_iff.1 h))
  have hc : xorSel L ((s : ℕ) ^^^ (s' : ℕ)) = xorSel L s ^^^ xorSel L s' := xorSel_xor _ _ _
  have z1 : T1 (xorSel L ((s : ℕ) ^^^ (s' : ℕ))) = 0 := by
    rw [hc, hT1, e1]; exact CharTwo.add_self_eq_zero _
  have z2 : T2 (xorSel L ((s : ℕ) ^^^ (s' : ℕ))) = 0 := by
    rw [hc, hT2, e2]; exact CharTwo.add_self_eq_zero _
  have z3 : ψ (xorSel L ((s : ℕ) ^^^ (s' : ℕ))) = 0 := by
    rw [hc, hψ, e3]; exact CharTwo.add_self_eq_zero _
  clear hc e1 e2 e3
  generalize (s : ℕ) ^^^ (s' : ℕ) = t at ht16 ht0 z1 z2 z3
  have zg : g (xorSel L t) = 0 := addFun_xorSel hg L (by simp [L, h1, h2, h3, h4]) t
  obtain ⟨y4, y5⟩ := hgψ _ zg z3
  have hmem : selSum Xs (xorSel L t) ∈ C := selSum_mem (forall_mem_of_forall₂ hXs) _
  have hbot : bottom (selSum Xs (xorSel L t)) = toMat 4 4 (xorSel Ub (xorSel L t)) :=
    bottom_selSum (hXs.imp fun _ _ h => h.2) _
  have hcc : xorSel Ub (xorSel L t)
      = xorSel [xorSel Ub e.v1, xorSel Ub e.v2, xorSel Ub e.v3, xorSel Ub e.v4] t :=
    xorSel_xorSel Ub L t
  have hk1 : bottom (selSum Xs (xorSel L t)) *ᵥ toVec 4 e.n1 = 0 := by
    rw [hbot, hcc]
    exact kills_xorSel (by simp [k11, k21, k31, k41]) t
  have hk2 : bottom (selSum Xs (xorSel L t)) *ᵥ toVec 4 e.n2 = 0 := by
    rw [hbot, hcc]
    exact kills_xorSel (by simp [k12, k22, k32, k42]) t
  have hY := hC.eq_zero_of_kills hmem (n1 := toVec 4 e.n1) (n2 := toVec 4 e.n2)
    (by rwa [Ne, toVec_eq_zero_iff (by norm_num; exact hl1)])
    (by rwa [Ne, toVec_eq_zero_iff (by norm_num; exact hl2)])
    (fun h => hne' (toVec_inj (by norm_num; exact hl1) (by norm_num; exact hl2) h))
    hk1 hk2 z1 z2 y4 y5
  have hb0 : toMat 4 4 (xorSel Ub (xorSel L t)) = 0 := by rw [← hbot, hY, map_zero]
  rw [toMat_eq_zero_iff (xorSel_lt hUb _), hcc] at hb0
  exact hinv t ht16 ht0 hb0

/-- A functional compatible with the tail is good. -/
theorem mem_good_of {Ub : List ℕ} {V : List VEntry} (hUb : ∀ u ∈ Ub, u < 2 ^ 16)
    (hV : V.all (VEntry.ok Ub) = true) (hne : 0 < V.length)
    {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) {Xs : List Mat56}
    (hXs : List.Forall₂ (fun X u => X ∈ C ∧ bottom X = toMat 4 4 u) Xs Ub)
    (φ : ℕ) (hφ : φ < 4096) (ψ : ℕ → ZMod 2) (hψ : ∀ c d, ψ (c ^^^ d) = ψ c + ψ d)
    (hgψ : ∀ c, ((par16 (φ &&& c) : ℕ) : ZMod 2) = 0 → ψ c = 0 →
      selSum Xs c 0 4 = 0 ∧ selSum Xs c 0 5 = 0) :
    φ ∈ goodUpTo V 4095 := by
  have hgood : good V φ = true := by
    unfold good
    rw [List.all_eq_true]
    intro e he
    by_contra hcon
    simp only [Bool.or_eq_true, eqN_iff, not_or] at hcon
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hcon
    have key : ∀ v, par16 (Nat.land φ v) ≠ 1 → ((par16 (φ &&& v) : ℕ) : ZMod 2) = 0 := by
      intro v hv
      have h1 := par16_le_one (Nat.land φ v)
      have : par16 (Nat.land φ v) = 0 := by omega
      change ((par16 (Nat.land φ v) : ℕ) : ZMod 2) = 0
      rw [this]; rfl
    exact entry_core hUb hC hXs (List.all_eq_true.1 hV e he) _ ψ (par16_and_xor φ) hψ hgψ
      (key _ c1) (key _ c2) (key _ c3) (key _ c4)
  rw [mem_goodUpTo]
  refine ⟨?_, by omega, hgood⟩
  rcases Nat.eq_zero_or_pos φ with h0 | h0
  · exfalso
    subst h0
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hne
    unfold good at hgood
    have := List.all_eq_true.1 hgood e he
    have hz : ∀ v, par16 (Nat.land 0 v) = 0 := by
      intro v
      have : Nat.land 0 v = 0 := Nat.zero_and v
      rw [this]; decide
    simp only [hz, Bool.or_eq_true, eqN_iff] at this
    omega
  · exact h0

/-- **Soundness of the filter.** The tail functionals and their sum are good. -/
theorem tails_mem_good {Ub : List ℕ} {V : List VEntry} {G : List ℕ} (hlen : Ub.length = 12)
    (hUb : ∀ u ∈ Ub, u < 2 ^ 16) (hV : V.all (VEntry.ok Ub) = true) (hne : 0 < V.length) (hG : goodUpTo V 4095 = G)
    {C : Submodule (ZMod 2) Mat56} (hC : IsCode C) {Xs : List Mat56}
    (hXs : List.Forall₂ (fun X u => X ∈ C ∧ bottom X = toMat 4 4 u) Xs Ub) :
    tailMask 4 Xs ∈ G ∧ tailMask 5 Xs ∈ G ∧ tailMask 4 Xs ^^^ tailMask 5 Xs ∈ G := by
  subst hG
  have hXl : Xs.length = 12 := hXs.length_eq.trans hlen
  have h4 := tailMask_lt 4 Xs
  have h5 := tailMask_lt 5 Xs
  rw [hXl] at h4 h5
  have hadd : ∀ j : Fin 6, ∀ c d, selSum Xs (c ^^^ d) 0 j = selSum Xs c 0 j + selSum Xs d 0 j :=
    fun j c d => by rw [selSum_xor, Matrix.add_apply]
  have t4 := fun c => selSum_tail 4 Xs (by omega) c
  have t5 := fun c => selSum_tail 5 Xs (by omega) c
  refine ⟨?_, ?_, ?_⟩
  · refine mem_good_of hUb hV hne hC hXs _ (by omega) (fun c => selSum Xs c 0 5) (hadd 5) ?_
    intro c hg hp
    exact ⟨by rw [t4, hg], hp⟩
  · refine mem_good_of hUb hV hne hC hXs _ (by omega) (fun c => selSum Xs c 0 4) (hadd 4) ?_
    intro c hg hp
    exact ⟨hp, by rw [t5, hg]⟩
  · refine mem_good_of hUb hV hne hC hXs _ (Nat.xor_lt_two_pow (n := 12) h4 h5)
      (fun c => selSum Xs c 0 4) (hadd 4) ?_
    intro c hg hp
    refine ⟨hp, ?_⟩
    rw [Nat.and_comm, par16_and_xor, Nat.and_comm, ← t4, Nat.and_comm, ← t5] at hg
    have hp' : selSum Xs c 0 4 = 0 := hp
    rwa [hp', zero_add] at hg

theorem noPair_false {G : List ℕ} (h : noPair G = true) {p q : ℕ} (hp : p ∈ G) (hq : q ∈ G)
    (hpq : p ^^^ q ∈ G) : False := by
  unfold noPair at h
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h p hp) q hq
  have h2 : memN (p.xor q) G = true := (memN_iff _ _).2 hpq
  rw [h2] at h1
  exact absurd h1 (by simp)

/-- A member of the first list of a pointwise check has a partner. -/
theorem exists_of_allZip {α β : Type} {f : α → β → Bool} {l₁ : List α} {l₂ : List β}
    (h : allZip f l₁ l₂ = true) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, f a b = true := by
  induction l₁ generalizing l₂ with
  | nil => simp at ha
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [allZip] at h
    | cons y ys =>
      simp only [allZip, Bool.and_eq_true] at h
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨y, by simp, h.1⟩
      · obtain ⟨b, hb, hfb⟩ := ih h.2 ha
        exact ⟨b, by simp [hb], hfb⟩

theorem mem_validPairs {G : List ℕ} {p q : ℕ} (hp : p ∈ G) (hq : q ∈ G) (hpq : p ^^^ q ∈ G) :
    (p, q) ∈ validPairs G := by
  unfold validPairs
  rw [List.mem_flatMap]
  refine ⟨p, hp, ?_⟩
  rw [List.mem_map]
  exact ⟨q, List.mem_filter.2 ⟨hq, by simpa using (memN_iff _ _).2 hpq⟩, rfl⟩

/-- **Soundness of a transport certificate.** The code contains, for every matrix `k` of the
kernel representative, a codeword with bottom block `A * k * B` and zero tail. -/
theorem trOk_sound {Ub : List ℕ} {Kb : ℕ → List ℕ} {t : ℕ × ℕ × ℕ × List ℕ}
    {C : Submodule (ZMod 2) Mat56} {Xs : List Mat56} (hlen : Ub.length = 12)
    (hXs : List.Forall₂ (fun X u => X ∈ C ∧ bottom X = toMat 4 4 u) Xs Ub)
    (h : trOk Ub Kb (tailMask 4 Xs, tailMask 5 Xs) t = true) :
    isInv t.2.1 = true ∧ isInv t.2.2.1 = true ∧
      ∀ k ∈ Kb t.1, ∃ X ∈ C, bottom X = toMat 4 4 (mm (mm t.2.1 k) t.2.2.1) ∧
        X 0 4 = 0 ∧ X 0 5 = 0 := by
  simp only [trOk, Bool.and_eq_true] at h
  obtain ⟨⟨hA, hB⟩, hz⟩ := h
  refine ⟨hA, hB, fun k hk => ?_⟩
  obtain ⟨c, -, hc⟩ := exists_of_allZip hz hk
  simp only [Bool.and_eq_true, eqN_iff] at hc
  obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
  have hXl : Xs.length ≤ 16 := by rw [hXs.length_eq, hlen]; norm_num
  refine ⟨selSum Xs c, selSum_mem (forall_mem_of_forall₂ hXs) c, ?_, ?_, ?_⟩
  · rw [bottom_selSum (hXs.imp fun _ _ h => h.2) c, hc1]
  · rw [selSum_tail 4 Xs hXl c]
    change ((par16 (Nat.land (tailMask 4 Xs) c) : ℕ) : ZMod 2) = 0
    rw [hc2]; rfl
  · rw [selSum_tail 5 Xs hXl c]
    change ((par16 (Nat.land (tailMask 5 Xs) c) : ℕ) : ZMod 2) = 0
    rw [hc3]; rfl

end CounterexampleEtzion
