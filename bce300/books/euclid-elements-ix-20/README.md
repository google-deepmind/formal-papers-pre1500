# Elements, Book IX, Proposition 20 (Infinitude of Prime Numbers)

> This formalization is of the specific edition of the work recorded in [`formalization.yaml`](formalization.yaml). Other editions, translations, or subsequent revisions may differ. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Euclid's *Elements*, Book IX, Proposition 20 (T. L. Heath translation, 1908; public domain, [source text](https://www.claymath.org/library/historical/euclid/files/elem.9.20.html)), in `Papers/euclid_elements_ix_20/Main.lean` (`namespace Papers.euclid_elements_ix_20`).

## Source & Attribution

- **Source:** Euclid, *Elements*, Book IX, Proposition 20 (c. 300 BCE); *The Thirteen Books of Euclid's Elements*, Vol. II, trans. T. L. Heath (Cambridge University Press, 1908), p. 412 — <https://www.claymath.org/library/historical/euclid/files/elem.9.20.html>
- **License:** `LicenseRef-PublicDomain` (public domain worldwide; Lean 4 formalization licensed under Apache-2.0)

## Main Definitions & Results

- `euclidLcm` and `euclidNumber`: the least common multiple `DE = S.lcm id` of an assigned finite set `S` of primes, and `EF = DE + 1`.
- `euclidLcm_isLeast_common_multiple`: verifies that `euclidLcm S` is indeed the least positive common multiple of `S`, and `euclidLcm_eq_prod_of_primes` records the relation to Elements IX.14 that it equals `∏ p ∈ S, p`.
- `euclid_vii_31_of_two_le` and `euclid_vii_31`: Book VII, Proposition 31 (every natural number `n ≥ 2` is divisible by some prime `g`, with `g < n` when `n` is composite).
- `euclid_ix_20_case_prime`, `euclid_ix_20_case_composite`, and `euclid_ix_20_exists_new_prime`: Euclid's prime/composite dichotomy on `EF = euclidNumber S`, producing a prime `g ∣ EF` with `g ∉ S`.
- `euclid_ix_20_more_primes`: for any finite set `S` of primes, there exists a finite set `T ⊇ S` of primes with `T.card = S.card + 1`.
- `euclid_ix_20_indexed` and `euclid_ix_20_three_primes`: any `n` primes `a : Fin n → ℕ` (and in particular any three primes `A, B, C`) admit a prime distinct from all of them.
- `euclid_ix_20_exists_card_primes` and `euclid_ix_20_exists_prime_gt`: arbitrary finite sets of `n` primes and primes exceeding any `N : ℕ`.
- `euclid_ix_20_infinite_primes`: `{p : ℕ | Nat.Prime p}.Infinite`.
- `nonvacuity_case_prime` (`{2, 3, 5}`, `EF = 31`) and `nonvacuity_case_composite` (`{2, 3, 5, 7, 11, 13}`, `EF = 30031 = 59 * 509`): concrete witnesses exercising both branches of the proof.

## Formalization Notes

- Follows Euclid's least-common-multiple construction (`euclidLcm S` and `euclidNumber S`) and Book VII, Proposition 31 directly rather than delegating to Mathlib's `Nat.exists_infinite_primes`.
- `euclid_ix_20_more_primes` holds for all finite sets `S` of primes including `S = ∅` (where `euclidLcm ∅ = 1` and `euclidNumber ∅ = 2`), and `euclid_ix_20_three_primes` / `euclid_ix_20_indexed` do not require the input primes to be pairwise distinct.
- Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
