/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

public section

namespace Papers.euclid_elements_ix_20

/-!
# Euclid's Elements, Book IX, Proposition 20 (Infinitude of Prime Numbers)

This module formalizes Euclid's proof of Proposition 20 of Book IX of the *Elements*
(`main.tex:9-30`):
> *Prime numbers are more than any assigned multitude of prime numbers.* (`main.tex:11`)

Following Euclid's exact argument, for any finite set `S` of prime numbers we take
`DE = euclidLcm S` to be the least common multiple of `S` and form `EF = DE + 1` (`main.tex:14`).
Either `EF` is itself prime and not in `S` (`main.tex:15-16`), or `EF` is composite and therefore
measured by some prime `G` (Book VII, Proposition 31, `main.tex:17-18`) which cannot belong to `S`
lest it measure the unit `DF = 1` (`main.tex:19-21`). In either case we obtain a prime outside `S`,
yielding strictly more primes than any assigned finite multitude (`main.tex:22`) and hence
infinitely many primes (`main.tex:24`).
-/

/-! ## Core Definitions -/

/-- The least common multiple of a finite set of natural numbers
(Elements IX.20, `main.tex:14`: the least number `DE` measured by the assigned primes). -/
@[expose] def euclidLcm (S : Finset ℕ) : ℕ :=
  S.lcm id

/-- One plus the least common multiple of a finite set of natural numbers
(Elements IX.20, `main.tex:14`: the number `EF` obtained by adding the unit `DF` to `DE`). -/
@[expose] def euclidNumber (S : Finset ℕ) : ℕ :=
  euclidLcm S + 1

/-! ## Section 1: Properties of the Least Common Multiple (`DE`) -/

/-- Every assigned number `p ∈ S` divides `euclidLcm S`
(Elements IX.20: `A, B, and C measure DE`). -/
theorem dvd_euclidLcm (S : Finset ℕ) (p : ℕ) (hp : p ∈ S) : p ∣ euclidLcm S :=
  Finset.dvd_lcm hp

/-- Any common multiple of all elements of `S` is divisible by `euclidLcm S`
(Elements IX.20: minimality property of `DE`). -/
theorem euclidLcm_dvd (S : Finset ℕ) (k : ℕ) (hk : ∀ p ∈ S, p ∣ k) : euclidLcm S ∣ k :=
  Finset.lcm_dvd hk

/-- The least common multiple of any finite set of primes is strictly positive
(Elements IX.20: `DE` is a positive number measured by the assigned primes). -/
lemma euclidLcm_pos_of_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    0 < euclidLcm S := by
  apply Nat.pos_of_ne_zero
  intro h
  rw [euclidLcm, Finset.lcm_eq_zero_iff] at h
  rcases h with ⟨p, hp, hp0⟩
  exact (hS p hp).ne_zero hp0

/-- `euclidLcm S` is indeed the least positive common multiple of all primes in `S`
(Elements IX.20: "For let the least number measured by A, B, C be taken, and let it be DE"). -/
theorem euclidLcm_isLeast_common_multiple (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    IsLeast {k : ℕ | 0 < k ∧ ∀ p ∈ S, p ∣ k} (euclidLcm S) :=
  ⟨⟨euclidLcm_pos_of_primes S hS, fun p hp => dvd_euclidLcm S p hp⟩,
    fun k ⟨hk_pos, hk_dvd⟩ => Nat.le_of_dvd hk_pos (euclidLcm_dvd S k hk_dvd)⟩

/-- Adding the unit to `euclidLcm S` yields a number at least `2`
(Elements IX.20: `EF = DE + 1 ≥ 2`). -/
lemma two_le_euclidNumber (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    2 ≤ euclidNumber S := by
  have h := euclidLcm_pos_of_primes S hS
  simp only [euclidNumber]
  omega

/-- Relation to Elements IX.14: for a finite set of primes, their least common multiple
equals their product. Euclid's proof of IX.20 below uses only common divisibility of
`euclidLcm S` and does not require this identity. -/
theorem euclidLcm_eq_prod_of_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    euclidLcm S = ∏ p ∈ S, p := by
  induction S using Finset.induction with
  | empty =>
    simp [euclidLcm]
  | @insert p s hp ih =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [euclidLcm, Finset.lcm_insert, Finset.prod_insert hp]
    change Nat.lcm p (euclidLcm s) = p * ∏ q ∈ s, q
    rw [ih hs_prime]
    have hcop : ∀ t : Finset ℕ,
        p ∉ t → (∀ q ∈ t, Nat.Prime q) → Nat.Coprime p (∏ q ∈ t, q) := by
      intro t
      induction t using Finset.induction with
      | empty =>
        intros
        simp
      | @insert q t hq iht =>
        intro hpt ht
        rw [Finset.prod_insert hq]
        refine Nat.Coprime.mul_right ?_
          (iht (fun h => hpt (Finset.mem_insert_of_mem h))
            (fun r hr => ht r (Finset.mem_insert_of_mem hr)))
        rw [hp_prime.coprime_iff_not_dvd]
        intro hdvd
        have heq : p = q :=
          (Nat.prime_dvd_prime_iff_eq hp_prime (ht q (Finset.mem_insert_self q t))).mp hdvd
        exact hpt (heq ▸ Finset.mem_insert_self q t)
    have hmul := Nat.gcd_mul_lcm p (∏ q ∈ s, q)
    rw [hcop s hp hs_prime, one_mul] at hmul
    exact hmul

/-! ## Section 2: Book VII, Proposition 31 (`VII.31`) -/

/-- Elements VII.31 (general form): every natural number `n ≥ 2` is measured
(divided) by some prime number. -/
theorem euclid_vii_31_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    ∃ g, Nat.Prime g ∧ g ∣ n := ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩

/-- Elements VII.31 (composite form): any non-prime natural number `n ≥ 2` is measured
by some prime number `g` strictly smaller than `n`. -/
theorem euclid_vii_31 (n : ℕ) (hn : 2 ≤ n) (hnot : ¬ Nat.Prime n) :
    ∃ g, Nat.Prime g ∧ g ∣ n ∧ g < n := by
  obtain ⟨g, hg, hdvd⟩ := euclid_vii_31_of_two_le n hn
  refine ⟨g, hg, hdvd, ?_⟩
  have hle : g ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hne : g ≠ n := by
    rintro rfl
    exact hnot hg
  omega

/-! ## Section 3: The Divisibility Contradiction (`DF = 1`) -/

/-- Elements IX.20 contradiction step: if a prime `p` divides `m` (`DE`), then `p`
cannot divide `m + 1` (`EF`), as otherwise `p` would divide the remainder `1` (`DF`). -/
lemma not_dvd_add_one_of_prime (p m : ℕ) (hp : Nat.Prime p) (hdvd : p ∣ m) :
    ¬ p ∣ m + 1 := by
  intro h
  exact hp.not_dvd_one ((Nat.dvd_add_right hdvd).mp h)

/-- Elements IX.20 exclusion step: any prime `g` dividing `euclidNumber S` cannot
belong to the assigned set `S`. -/
lemma not_mem_of_prime_dvd_euclidNumber (S : Finset ℕ) (g : ℕ)
    (hg : Nat.Prime g) (hdvd : g ∣ euclidNumber S) : g ∉ S := by
  intro hmem
  exact not_dvd_add_one_of_prime g (euclidLcm S) hg (dvd_euclidLcm S g hmem) hdvd

/-! ## Section 4: The Two Cases of Elements IX.20 -/

/-- Elements IX.20, Case 1: if `EF = euclidNumber S` is prime, then `EF ∉ S`,
and adjoining `EF` to `S` gives `S.card + 1` primes. -/
lemma euclid_ix_20_case_prime (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hprime : Nat.Prime (euclidNumber S)) :
    euclidNumber S ∉ S ∧
      (∀ p ∈ insert (euclidNumber S) S, Nat.Prime p) ∧
      (insert (euclidNumber S) S).card = S.card + 1 := by
  have hnotmem : euclidNumber S ∉ S :=
    not_mem_of_prime_dvd_euclidNumber S (euclidNumber S) hprime (dvd_refl _)
  refine ⟨hnotmem, ?_, Finset.card_insert_of_notMem hnotmem⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hpS
  · exact hprime
  · exact hS p hpS

/-- Elements IX.20, Case 2: if `EF = euclidNumber S` is not prime, then by VII.31
some prime `G` divides `EF`, satisfies `G ∉ S`, and adjoining `G` to `S` gives
`S.card + 1` primes. -/
lemma euclid_ix_20_case_composite (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hnot : ¬ Nat.Prime (euclidNumber S)) :
    ∃ g, Nat.Prime g ∧ g ∣ euclidNumber S ∧ g ∉ S ∧
      (∀ p ∈ insert g S, Nat.Prime p) ∧
      (insert g S).card = S.card + 1 := by
  have h2 : 2 ≤ euclidNumber S := two_le_euclidNumber S hS
  obtain ⟨g, hg, hdvd, _⟩ := euclid_vii_31 (euclidNumber S) h2 hnot
  have hnotmem : g ∉ S := not_mem_of_prime_dvd_euclidNumber S g hg hdvd
  refine ⟨g, hg, hdvd, hnotmem, ?_, Finset.card_insert_of_notMem hnotmem⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hpS
  · exact hg
  · exact hS p hpS

/-- Elements IX.20 combined construction: for any finite set `S` of primes, there
exists a prime `g` dividing `euclidNumber S` with `g ∉ S`. -/
theorem euclid_ix_20_exists_new_prime (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ g, Nat.Prime g ∧ g ∣ euclidNumber S ∧ g ∉ S := by
  by_cases h : Nat.Prime (euclidNumber S)
  · exact ⟨euclidNumber S, h, dvd_rfl, (euclid_ix_20_case_prime S hS h).1⟩
  · obtain ⟨g, hg, hdvd, hnotmem, -, -⟩ := euclid_ix_20_case_composite S hS h
    exact ⟨g, hg, hdvd, hnotmem⟩

/-! ## Section 5: Main Theorems — Elements, Book IX, Proposition 20 -/

/-- Elements IX.20 (main statement): prime numbers are more than any assigned finite
multitude `S` of prime numbers — there exists a finite set `T ⊇ S` of primes with
`T.card = S.card + 1`. -/
theorem euclid_ix_20_more_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) ∧ S ⊆ T ∧ T.card = S.card + 1 := by
  obtain ⟨g, hg, _, hgS⟩ := euclid_ix_20_exists_new_prime S hS
  refine ⟨insert g S, ?_, Finset.subset_insert g S, Finset.card_insert_of_notMem hgS⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hpS
  · exact hg
  · exact hS p hpS

/-- Elements IX.20 (indexed finite-family formulation): given any `n` primes
`a₀, …, a_{n-1}`, there exists a prime `g` distinct from all of them. -/
theorem euclid_ix_20_indexed {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, Nat.Prime (a i)) :
    ∃ g, Nat.Prime g ∧ ∀ i, g ≠ a i := by
  have hS : ∀ p ∈ Finset.univ.image a, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact ha i
  rcases euclid_ix_20_exists_new_prime (Finset.univ.image a) hS with ⟨g, hg, _, hnot⟩
  refine ⟨g, hg, fun i hgi => hnot ?_⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hgi.symm⟩

/-- Elements IX.20 (Euclid's three-prime illustration): given any three primes
`A, B, C`, there exists a prime `G` distinct from `A, B, C`. -/
theorem euclid_ix_20_three_primes (A B C : ℕ)
    (hA : Nat.Prime A) (hB : Nat.Prime B) (hC : Nat.Prime C) :
    ∃ g, Nat.Prime g ∧ g ≠ A ∧ g ≠ B ∧ g ≠ C := by
  obtain ⟨g, hg, -, hnot⟩ := euclid_ix_20_exists_new_prime ({A, B, C} : Finset ℕ) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨g, hg, hnot⟩

/-- Elements IX.20 (arbitrary finite cardinality): for every `n : ℕ`, there exists
a finite set of `n` distinct prime numbers. -/
theorem euclid_ix_20_exists_card_primes (n : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ S.card = n := by
  induction n with
  | zero =>
    exact ⟨∅, by simp, rfl⟩
  | succ n ih =>
    rcases ih with ⟨S, hS, hcard⟩
    rcases euclid_ix_20_more_primes S hS with ⟨T, hT, _, hTcard⟩
    exact ⟨T, hT, by rw [hTcard, hcard]⟩

/-- Elements IX.20 (unboundedness): for every natural number `N`, there exists a
prime number `p > N`. -/
theorem euclid_ix_20_exists_prime_gt (N : ℕ) :
    ∃ p, N < p ∧ Nat.Prime p := by
  let S : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  have hS : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  obtain ⟨g, hg_prime, _, hg_not_mem⟩ := euclid_ix_20_exists_new_prime S hS
  refine ⟨g, ?_, hg_prime⟩
  by_contra h
  have hlt : g < N + 1 := by omega
  exact hg_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hg_prime⟩)

/-- Elements IX.20 (infinitude of primes): the set of prime numbers is infinite. -/
theorem euclid_ix_20_infinite_primes :
    {p : ℕ | Nat.Prime p}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hNp, hp⟩ := euclid_ix_20_exists_prime_gt N
  exact ⟨p, hp, hNp⟩

/-! ## Section 6: Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Case 1 of Elements IX.20: for `{2, 3, 5}`,
`DE = 30`, `EF = 31` is prime, and `31 ∉ {2, 3, 5}`. -/
theorem nonvacuity_case_prime :
    (∀ p ∈ ({2, 3, 5} : Finset ℕ), Nat.Prime p) ∧
      euclidLcm {2, 3, 5} = 30 ∧
      euclidNumber {2, 3, 5} = 31 ∧
      Nat.Prime (euclidNumber {2, 3, 5}) ∧
      euclidNumber {2, 3, 5} ∉ ({2, 3, 5} : Finset ℕ) := by
  have hlcm : euclidLcm ({2, 3, 5} : Finset ℕ) = 30 := by
    simp only [euclidLcm, Finset.lcm_insert, id_eq, Finset.lcm_singleton, normalize_eq]
    decide
  have hnum : euclidNumber ({2, 3, 5} : Finset ℕ) = 31 := by
    simp [euclidNumber, hlcm]
  refine ⟨?_, hlcm, hnum, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  · rw [hnum]
    norm_num
  · rw [hnum]
    simp

/-- Non-vacuity witness for Case 2 of Elements IX.20: for `{2, 3, 5, 7, 11, 13}`,
`DE = 30030`, `EF = 30031 = 59 * 509` is composite, and `59` is a prime dividing
`EF` with `59 ∉ S`. -/
theorem nonvacuity_case_composite :
    (∀ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Nat.Prime p) ∧
      euclidLcm {2, 3, 5, 7, 11, 13} = 30030 ∧
      euclidNumber {2, 3, 5, 7, 11, 13} = 30031 ∧
      ¬ Nat.Prime (euclidNumber {2, 3, 5, 7, 11, 13}) ∧
      Nat.Prime 59 ∧
      59 ∣ euclidNumber {2, 3, 5, 7, 11, 13} ∧
      59 ∉ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
  have hprimes : ∀ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hlcm : euclidLcm ({2, 3, 5, 7, 11, 13} : Finset ℕ) = 30030 := by
    rw [euclidLcm_eq_prod_of_primes _ hprimes]
    decide
  have hnum : euclidNumber ({2, 3, 5, 7, 11, 13} : Finset ℕ) = 30031 := by
    simp [euclidNumber, hlcm]
  refine ⟨hprimes, hlcm, hnum, ?_, by norm_num, ?_, by decide⟩
  · rw [hnum]
    intro h
    rcases h.eq_one_or_self_of_dvd 59 ⟨509, by norm_num⟩ with h59 | h59 <;> norm_num at h59
  · rw [hnum]
    exact ⟨509, by norm_num⟩

end Papers.euclid_elements_ix_20

end
