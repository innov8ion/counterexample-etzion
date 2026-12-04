module

public import Mathlib
public import CounterexampleEtzion.Defs
public import CounterexampleEtzion.Lemmas.CheckersSpec
public import CounterexampleEtzion.Lemmas.RankCheck

@[expose] public section

/-!
# Soundness of the exact-rank checker

`rankOk x m n S` certifies that the matrix `toMat m n x` has rank `|S|`; `ranksOf` runs it over
the codewords `xorSel gens k` of a code; and from a full run over all `2 ^ gens.length`
selectors, with the zero codeword the only one of rank `0`, the code spanned by the generators
has dimension `gens.length` and rank counts given by the certified ranks.
-/

namespace CounterexampleEtzion

namespace RankCert

section helpers

attribute [local instance high] Ring.toAddCommGroup

/-- The selected rows form a sublist. -/
theorem selRows_sublist (l : List ℕ) (S : ℕ) : (selRows l S).Sublist l := by
  induction l generalizing S with
  | nil => exact List.Sublist.slnil
  | cons r rs ih =>
    unfold selRows
    split
    · exact (ih _).cons_cons r
    · exact (ih _).cons r

/-- `allNZ` gives nonzero XORs. -/
theorem xorSel_ne_zero_of_allNZ {b : List ℕ} {K : ℕ} (h : allNZ b K = true) :
    ∀ c, 1 ≤ c → c ≤ K → xorSel b c ≠ 0 := by
  induction K with
  | zero => intro c h1 h2; omega
  | succ K ih =>
    simp only [allNZ, Bool.and_eq_true] at h
    intro c h1 h2
    rcases Nat.lt_or_ge c (K + 1) with hc | hc
    · exact ih h.2 c h1 (by omega)
    · obtain rfl : c = K + 1 := by omega
      exact (nz_iff _).1 h.1

/-- `xorSel` on vector codes is `selSum` on vectors. -/
theorem toVec_xorSel (n : ℕ) (l : List ℕ) (c : ℕ) :
    toVec n (xorSel l c) = selSum (l.map (toVec n)) c := by
  induction l generalizing c with
  | nil => simp [xorSel, selSum, toVec_zero]
  | cons b bs ih =>
    rw [xorSel_cons, toVec_xor, ih]
    simp only [List.map_cons, selSum]
    split <;> simp [toVec_zero]

/-- Every selector below `2 ^ L.length` maps into the span. -/
def selMap {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (L : List M) :
    Fin (2 ^ L.length) → Submodule.span (ZMod 2) {y | y ∈ L} := fun s =>
  ⟨selSum L s, selSum_mem (fun _ hx => Submodule.subset_span hx) _⟩

theorem selMap_bijective {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (L : List M)
    (hne : ∀ s, s ≠ 0 → s < 2 ^ L.length → selSum L s ≠ 0) :
    Function.Bijective (selMap L) := by
  constructor
  · intro s t hst
    have he : selSum L (s : ℕ) = selSum L t := congrArg Subtype.val hst
    have hx : selSum L ((s : ℕ) ^^^ t) = 0 := by
      rw [selSum_xor, he]
      rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
    by_contra hst'
    have hne' : (s : ℕ) ^^^ t ≠ 0 := by
      rw [Ne, Nat.xor_eq_zero_iff]
      exact fun h => hst' (Fin.ext h)
    exact hne _ hne' (Nat.xor_lt_two_pow s.isLt t.isLt) hx
  · rintro ⟨M, hM⟩
    obtain ⟨s, hs, hMs⟩ := exists_selSum_of_mem_span hM
    exact ⟨⟨s, hs⟩, Subtype.ext hMs.symm⟩

theorem finrank_span_list {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Module.Finite (ZMod 2) M] (L : List M)
    (hne : ∀ s, s ≠ 0 → s < 2 ^ L.length → selSum L s ≠ 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {y | y ∈ L}) = L.length := by
  have hcard := Nat.card_eq_of_bijective _ (selMap_bijective L hne)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Submodule.span (ZMod 2) {y | y ∈ L}), Nat.card_zmod, Nat.card_fin] at hcard
  exact Nat.pow_right_injective le_rfl hcard.symm

/-- The rows of `rowsOf` are the rows of `toMat`. -/
theorem toVec_rowsOf (x m n : ℕ) (i : Fin m) :
    toVec n (Nat.land (Nat.shiftRight x (n * i)) (2 ^ n - 1)) = toMat m n x i := by
  funext j
  simp only [toVec, toMat, Matrix.of_apply, bitF]
  show (if ((x >>> (n * i)) &&& (2 ^ n - 1)).testBit j then _ else _) = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  simp [j.isLt]

theorem lt_of_mem_rowsOf {x m n v : ℕ} (h : v ∈ rowsOf x m n) : v < 2 ^ n := by
  simp only [rowsOf, List.mem_map, List.mem_range] at h
  obtain ⟨i, -, rfl⟩ := h
  exact Nat.and_lt_two_pow _ (by have := Nat.two_pow_pos n; omega)

theorem rank_toMat_of_rankOk' {x m n S : ℕ} (h : rankOk x m n S = true) :
    (toMat m n x).rank = (selRows (rowsOf x m n) S).length := by
  simp only [rankOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hnz, hspan⟩ := h
  set rs := rowsOf x m n with hrs
  set b := selRows rs S with hb
  have hbrs : ∀ v ∈ b, v ∈ rs := fun v hv => (selRows_sublist rs S).subset hv
  have hblt : ∀ v ∈ b, v < 2 ^ n := fun v hv => lt_of_mem_rowsOf (hbrs v hv)
  have hrow : Submodule.span (ZMod 2) (Set.range (toMat m n x).row) =
      Submodule.span (ZMod 2) {y | y ∈ b.map (toVec n)} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hmem : Nat.land (Nat.shiftRight x (n * i)) (2 ^ n - 1) ∈ rs := by
        rw [hrs, rowsOf]
        exact List.mem_map.2 ⟨i, List.mem_range.2 i.isLt, rfl⟩
      obtain ⟨c, hc⟩ := (inSpan_iff _ _).1 (hspan _ hmem)
      show toMat m n x i ∈ _
      rw [← toVec_rowsOf, hc, toVec_xorSel]
      exact selSum_mem (fun _ hy => Submodule.subset_span hy) _
    · rw [Submodule.span_le]
      intro y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      have hv' := hbrs v hv
      rw [hrs, rowsOf, List.mem_map] at hv'
      obtain ⟨i, hi, rfl⟩ := hv'
      refine Submodule.subset_span ⟨⟨i, List.mem_range.1 hi⟩, ?_⟩
      show toMat m n x ⟨i, _⟩ = _
      rw [← toVec_rowsOf]
  rw [Matrix.rank_eq_finrank_span_row, hrow, finrank_span_list, List.length_map]
  intro s hs0 hs
  rw [List.length_map] at hs
  rw [← toVec_xorSel, Ne, toVec_eq_zero_iff (xorSel_lt hblt s)]
  exact xorSel_ne_zero_of_allNZ hnz s (by omega) (by omega)

/-- What a successful `ranksOf` run certifies. -/
theorem ranksOf_spec (gens : List ℕ) (m n : ℕ) : ∀ (k : ℕ) (cert l : List ℕ),
    ranksOf gens m n k cert = some l →
    l.length = cert.length ∧
      ∀ i < cert.length, (toMat m n (xorSel gens (k + i))).rank = l.getD i 0 := by
  intro k cert
  induction cert generalizing k with
  | nil =>
    intro l h
    simp only [ranksOf, Option.some.injEq] at h
    subst h
    simp
  | cons S ss ih =>
    intro l h
    simp only [ranksOf] at h
    split at h
    · rename_i hok
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hlen, hr⟩ := ih (k + 1) l' hl'
      refine ⟨by simp [hlen], ?_⟩
      intro i hi
      cases i with
      | zero => simp [rank_toMat_of_rankOk' hok]
      | succ j =>
        simp only [List.getD_cons_succ]
        rw [← hr j (by simp at hi; omega)]
        congr 3
        omega
    · simp at h

theorem count_eq_sum (k : ℕ) :
    ∀ l : List ℕ, l.count k = ∑ i ∈ Finset.range l.length, if l.getD i 0 = k then 1 else 0
  | [] => by simp
  | a :: t => by
    rw [List.count_cons, count_eq_sum k t, List.length_cons, Finset.sum_range_succ']
    simp

theorem card_fin_subtype (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    Nat.card {s : Fin N // p s} = ∑ i ∈ Finset.range N, if p i then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if p i then 1 else 0)]

theorem span_of_ranksOf' {m n : ℕ} (gens cert l : List ℕ)
    (hlen : cert.length = 2 ^ gens.length) (h : ranksOf gens m n 0 cert = some l)
    (h0 : l.count 0 = 1) :
    Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun i : Fin gens.length => toMat m n gens[i])) =
      gens.length ∧
    ∀ k, rankCount
        (Submodule.span (ZMod 2) (Set.range fun i : Fin gens.length => toMat m n gens[i])) k =
      l.count k := by
  obtain ⟨hl, hr⟩ := ranksOf_spec gens m n 0 cert l h
  simp only [zero_add] at hr
  set L := gens.map (toMat m n) with hL
  have hLlen : L.length = gens.length := by simp [hL]
  have hset : (Set.range fun i : Fin gens.length => toMat m n gens[i]) = {y | y ∈ L} := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact List.mem_map.2 ⟨gens[i], List.getElem_mem _, rfl⟩
    · intro hy
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [hset]
  have hsel : ∀ s, selSum L s = toMat m n (xorSel gens s) := fun s => (toMat_xorSel m n gens s).symm
  have hrL : ∀ s, s < 2 ^ L.length → (selSum L s).rank = l.getD s 0 := by
    intro s hs
    rw [hsel, hr s (by rw [hlen, ← hLlen]; exact hs)]
  have hpos : 0 < l.length := by rw [hl, hlen]; exact Nat.two_pow_pos _
  have hl0 : l.getD 0 0 = 0 := by
    rw [← hrL 0 (Nat.two_pow_pos _), selSum_zero, Matrix.rank_zero]
  have hlne : ∀ s, s ≠ 0 → s < l.length → l.getD s 0 ≠ 0 := by
    obtain ⟨a, t, rfl⟩ : ∃ a t, l = a :: t := by
      cases l with
      | nil => simp at hpos
      | cons a t => exact ⟨a, t, rfl⟩
    simp only [List.getD_cons_zero] at hl0
    subst hl0
    rw [List.count_cons] at h0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.add_eq_right, List.count_eq_zero] at h0
    intro s hs0 hs
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
    simp only [List.getD_cons_succ, List.length_cons] at hs ⊢
    rw [List.getD_eq_getElem _ _ (by omega)]
    intro hz
    exact h0 (hz ▸ List.getElem_mem _)
  have hne : ∀ s, s ≠ 0 → s < 2 ^ L.length → selSum L s ≠ 0 := by
    intro s hs0 hs hz
    have := hrL s hs
    rw [hz, Matrix.rank_zero] at this
    exact hlne s hs0 (by rw [hl, hlen, ← hLlen]; exact hs) this.symm
  have hbij := selMap_bijective L hne
  refine ⟨by rw [finrank_span_list L hne, hLlen], fun k => ?_⟩
  unfold rankCount
  let g : {s : Fin (2 ^ L.length) // l.getD s 0 = k} →
      {M : Matrix (Fin m) (Fin n) (ZMod 2) // M ∈ Submodule.span (ZMod 2) {y | y ∈ L} ∧
        M.rank = k} := fun s =>
    ⟨selSum L s.1, (selMap L s.1).2, by rw [hrL _ s.1.isLt, s.2]⟩
  have hg : Function.Bijective g := by
    constructor
    · intro s t hst
      apply Subtype.ext
      apply hbij.1
      have := congrArg Subtype.val hst
      exact Subtype.ext this
    · rintro ⟨M, hM, hk⟩
      obtain ⟨s, hs⟩ := hbij.2 ⟨M, hM⟩
      have hsM : selSum L s = M := congrArg Subtype.val hs
      refine ⟨⟨s, ?_⟩, Subtype.ext hsM⟩
      rw [← hrL _ s.isLt, hsM, hk]
  rw [← Nat.card_eq_of_bijective g hg, card_fin_subtype (2 ^ L.length) (fun i => l.getD i 0 = k),
    count_eq_sum, hl, hlen, hLlen]

end helpers

end RankCert

open RankCert

/-- A certificate accepted by `rankOk` gives the exact rank. -/
theorem rank_toMat_of_rankOk {x m n S : ℕ} (h : rankOk x m n S = true) :
    (toMat m n x).rank = (selRows (rowsOf x m n) S).length :=
  rank_toMat_of_rankOk' h

/-- `ranksOf` over a concatenation of certificate lists. -/
theorem ranksOf_append (gens : List ℕ) (m n k : ℕ) (c₁ c₂ : List ℕ) :
    ranksOf gens m n k (c₁ ++ c₂) =
      (ranksOf gens m n k c₁).bind fun l₁ =>
        (ranksOf gens m n (k + c₁.length) c₂).map fun l₂ => l₁ ++ l₂ := by
  induction c₁ generalizing k with
  | nil =>
    rw [List.nil_append]
    cases ranksOf gens m n k c₂ <;> simp [ranksOf]
  | cons S ss ih =>
    simp only [List.cons_append, ranksOf]
    split
    · rw [ih]
      rw [show k + (S :: ss).length = k + 1 + ss.length by simp; omega]
      cases ranksOf gens m n (k + 1) ss <;> simp [Function.comp_def]
    · simp

/-- From a full run of the checker: the span of the generators has dimension `gens.length`, and
it has `l.count k` members of rank `k`, for every `k`. -/
theorem span_of_ranksOf {m n : ℕ} (gens cert l : List ℕ)
    (hlen : cert.length = 2 ^ gens.length) (h : ranksOf gens m n 0 cert = some l)
    (h0 : l.count 0 = 1) :
    Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun i : Fin gens.length => toMat m n gens[i])) =
      gens.length ∧
    ∀ k, rankCount
        (Submodule.span (ZMod 2) (Set.range fun i : Fin gens.length => toMat m n gens[i])) k =
      l.count k :=
  span_of_ranksOf' gens cert l hlen h h0

end CounterexampleEtzion
