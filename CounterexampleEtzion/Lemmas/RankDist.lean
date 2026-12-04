module

public import CounterexampleEtzion.Lemmas.RankCert
public import CounterexampleEtzion.Lemmas.Cert.Rank
public import CounterexampleEtzion.Lemmas.FamilyCodes

@[expose] public section

/-!
# The rank distributions of arXiv:2608.08478v2

`codeE` and `codeE5` are the spans of the matrices with codes `Cert.rankEGens` and
`Cert.rankE5Gens`; the kernel-checked certificates of `Lemmas/Cert/Rank.lean` give their exact
rank counts through `span_of_ranksOf`. The recursive codes follow from `codeE` by
`codeFamily_rank_distribution_of_base`.
-/

namespace CounterexampleEtzion

/-- Split an `Option.map … = some v` into the value and its image. -/
theorem exists_of_map_eq_some {α β : Type} {o : Option α} {f : α → β} {v : β}
    (h : o.map f = some v) : ∃ a, o = some a ∧ f a = v := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

/-- The span of matrices supported on `c` is supported on `c`. -/
theorem supportedOn_span {m n : ℕ} {c : Fin n → ℕ} {ι : Type*}
    (g : ι → Matrix (Fin m) (Fin n) (ZMod 2)) (hg : ∀ i, SupportedOn c (g i)) :
    ∀ M ∈ Submodule.span (ZMod 2) (Set.range g), SupportedOn c M := by
  intro M hM
  induction hM using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hg i
  | zero => intro i j _; rfl
  | add y z _ _ hy hz =>
    intro i j hij
    rw [Matrix.add_apply, hy i j hij, hz i j hij, add_zero]
  | smul a y _ hy =>
    intro i j hij
    rw [Matrix.smul_apply, hy i j hij, smul_zero]

theorem genE_eq : genE = fun i : Fin Cert.rankEGens.length => toMat 5 6 Cert.rankEGens[i] := by
  have h : ∀ i : Fin 11, genE i = toMat 5 6 (Cert.rankEGens.getD i 0) := by decide +kernel
  funext i
  rw [h i, List.getD_eq_getElem _ _ i.2]
  rfl

theorem genE5_eq :
    genE5 = fun i : Fin Cert.rankE5Gens.length => toMat 4 5 Cert.rankE5Gens[i] := by
  have h : ∀ i : Fin 6, genE5 i = toMat 4 5 (Cert.rankE5Gens.getD i 0) := by decide +kernel
  funext i
  rw [h i, List.getD_eq_getElem _ _ i.2]
  rfl

theorem genE_supported : ∀ i, SupportedOn diagramE (genE i) := by
  have h : ∀ i : Fin 11, ∀ p : Fin 5 × Fin 6, diagramE p.2 ≤ (p.1 : ℕ) → genE i p.1 p.2 = 0 := by
    decide +kernel
  exact fun i r c hrc => h i (r, c) hrc

theorem genE5_supported : ∀ i, SupportedOn diagramE5 (genE5 i) := by
  have h : ∀ i : Fin 6, ∀ p : Fin 4 × Fin 5, diagramE5 p.2 ≤ (p.1 : ℕ) → genE5 i p.1 p.2 = 0 := by
    decide +kernel
  exact fun i r c hrc => h i (r, c) hrc

/-- The full certificate list for `codeE` and its certified ranks. -/
theorem ranksOf_rankE : ∃ l, ranksOf Cert.rankEGens 5 6 0
      (Cert.rankECert0 ++ Cert.rankECert1 ++ Cert.rankECert2 ++ Cert.rankECert3) = some l ∧
      l.count 0 = 1 ∧ l.count 3 = 605 ∧ l.count 4 = 1098 ∧ l.count 5 = 344 := by
  obtain ⟨l0, h0, t0⟩ := exists_of_map_eq_some Cert.rankECert0_ok
  obtain ⟨l1, h1, t1⟩ := exists_of_map_eq_some Cert.rankECert1_ok
  obtain ⟨l2, h2, t2⟩ := exists_of_map_eq_some Cert.rankECert2_ok
  obtain ⟨l3, h3, t3⟩ := exists_of_map_eq_some Cert.rankECert3_ok
  have e0 : (0 : ℕ) + Cert.rankECert0.length = 512 := by decide +kernel
  have e1 : (0 : ℕ) + (Cert.rankECert0 ++ Cert.rankECert1).length = 1024 := by decide +kernel
  have e2 : (0 : ℕ) + (Cert.rankECert0 ++ Cert.rankECert1 ++ Cert.rankECert2).length = 1536 := by
    decide +kernel
  refine ⟨l0 ++ l1 ++ l2 ++ l3, ?_, ?_⟩
  · rw [ranksOf_append, ranksOf_append, ranksOf_append, h0, e0, h1, e1, h2, e2, h3]
    rfl
  · simp only [List.map_cons, List.map_nil, List.cons.injEq] at t0 t1 t2 t3
    simp only [List.count_append]
    omega

theorem ranksOf_rankE5 : ∃ l, ranksOf Cert.rankE5Gens 4 5 0 Cert.rankE5Cert0 = some l ∧
      l.count 0 = 1 ∧ l.count 3 = 57 ∧ l.count 4 = 6 := by
  obtain ⟨l, h, t⟩ := exists_of_map_eq_some Cert.rankE5Cert0_ok
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at t
  exact ⟨l, h, t.1, t.2.1, t.2.2.1⟩

/-- Section 6: the rank distribution `0^1 3^605 4^1098 5^344` of `codeE`. -/
theorem rank_distribution_codeE :
    (∀ M ∈ codeE, SupportedOn diagramE M) ∧ Module.finrank (ZMod 2) codeE = 11 ∧
      rankCount codeE 0 = 1 ∧ rankCount codeE 3 = 605 ∧ rankCount codeE 4 = 1098 ∧
      rankCount codeE 5 = 344 := by
  obtain ⟨l, hl, c0, c3, c4, c5⟩ := ranksOf_rankE
  have hlen : (Cert.rankECert0 ++ Cert.rankECert1 ++ Cert.rankECert2 ++ Cert.rankECert3).length =
      2 ^ Cert.rankEGens.length := by decide +kernel
  obtain ⟨hdim, hcount⟩ := span_of_ranksOf Cert.rankEGens _ l hlen hl c0
  have hC : codeE = Submodule.span (ZMod 2)
      (Set.range fun i : Fin Cert.rankEGens.length => toMat 5 6 Cert.rankEGens[i]) := by
    rw [codeE, genE_eq]
    rfl
  refine ⟨supportedOn_span genE genE_supported, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC, hdim]; rfl
  all_goals rwa [hC, hcount]

/-- After Corollary 10: the rank distribution of `codeFamily t`. -/
theorem rank_distribution_codeFamily (t : ℕ) :
    (∀ M ∈ codeFamily t, SupportedOn (diagramFamily t) M) ∧
      Module.finrank (ZMod 2) (codeFamily t) = 11 ∧
      rankCount (codeFamily t) 0 = 1 ∧ rankCount (codeFamily t) (t + 3) = 605 ∧
      rankCount (codeFamily t) (t + 4) = 1098 ∧ rankCount (codeFamily t) (t + 5) = 344 :=
  codeFamily_rank_distribution_of_base rank_distribution_codeE t

/-- Remark 8: the rank distribution `0^1 3^57 4^6` of `codeE5`. -/
theorem rank_distribution_codeE5 :
    (∀ M ∈ codeE5, SupportedOn diagramE5 M) ∧ Module.finrank (ZMod 2) codeE5 = 6 ∧
      rankCount codeE5 0 = 1 ∧ rankCount codeE5 3 = 57 ∧ rankCount codeE5 4 = 6 := by
  obtain ⟨l, hl, c0, c3, c4⟩ := ranksOf_rankE5
  have hlen : Cert.rankE5Cert0.length = 2 ^ Cert.rankE5Gens.length := by decide +kernel
  obtain ⟨hdim, hcount⟩ := span_of_ranksOf Cert.rankE5Gens _ l hlen hl c0
  have hC : codeE5 = Submodule.span (ZMod 2)
      (Set.range fun i : Fin Cert.rankE5Gens.length => toMat 4 5 Cert.rankE5Gens[i]) := by
    rw [codeE5, genE5_eq]
    rfl
  refine ⟨supportedOn_span genE5 genE5_supported, ?_, ?_, ?_, ?_⟩
  · rw [hC, hdim]; rfl
  all_goals rwa [hC, hcount]

end CounterexampleEtzion
