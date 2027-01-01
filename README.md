# Equivalence of Weighted One-Counter Automata

Standalone Lean 4 formalization prepared for Palomar submission.

- **Preprint (Zenodo Concept DOI)**: https://doi.org/10.5281/zenodo.25850846
- **Latest Manuscript Deposit**: https://doi.org/10.5281/zenodo.25850847 (v1.0.1, 31 December 2026)
- **Authors**: Qian Peng ([ORCID: 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu
- **Correspondence**: `qianpeng@student.unimelb.edu.au`
- **Repository**: https://github.com/zxcipo753/weighted-one-counter-automata-equivalence-pspace

## Mathematical Scope Summary

WocaChallenge formalizes singly exponential shortest-distinguishing-word bounds for field-weighted one-counter automata with finitely many successful paths per word before cancellation, a binary decider with polynomially bounded persistent registers over Q and for unambiguous Boolean acceptors / indexed one-counter grammars, and undecidability of language equivalence/universality at every fixed finite ambiguity bound c >= 2 (contrasting with decidability of rational counting-series equality).

## Structure

- `Woca/` and `Woca.lean`: Lean 4 proof development in this repository (`Lean 4.35.0`, pinned `mathlib4`).
- `WocaChallenge.lean`: standalone theorem/definition interface importing Mathlib only and declaring `WocaChallenge` targets (`sorry`-stubbed for `lake comparator`).
- `WocaSolution.lean`: solution module re-exporting `Woca`.
- `comparator.json`: machine comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml`: structured metadata, scope boundaries, and known gaps (Palomar schema v0.4 profile preserving author ORCID fields and `background` source relations).

## Exported Challenge Targets (8)

- `Woca.Space.uniform_rational`: Polynomial register bound and Boolean decision of pointwise silent-series equality over Q under finite success.
- `Woca.Space.uniform_unambiguous`: Polynomial register bound plus equivalence/universality decisions for unambiguous silent acceptors, drained grammars, and ZeroEnd supplied grammars.
- `Woca.Machine.realtime_bound`: Shortest distinguishing word witness bound (b = 1) over an arbitrary field for real-time automata.
- `Woca.Machine.silent_bound`: Shortest distinguishing word witness bound (b = p) over an arbitrary field under finite silent success.
- `Woca.Acceptor.silent_witness`: Minimal lexicographic language witness (b = p) for subsingleton-path silent acceptors.
- `Woca.Acceptor.grammar_witness`: Minimal lexicographic language witness (b = p) for drained generated trees of unambiguous grammars.
- `Woca.Counter.ambiguity_two`: Noncomputability of universal-language equivalence under an at-most-c paths-per-word promise for every fixed c >= 2.
- `Woca.Counter.grammar_ambiguity_two`: Noncomputability of universal-language equivalence for indexed one-counter grammars under at-most-c parse trees per word (after reading).

## Alignment & Exclusions

Only the 8 targets above (derived from Theorems 1-2 and Corollary 2) are exposed in `comparator.json`; effective-field decidability outside Q, uniform Turing-machine binary-tape PSPACE reductions, Lemmas 3-5, Theorem 6, and unnumbered manuscript propositions remain outside Comparator targets.

## License

This Lean 4 repository branch is licensed under the [MIT License](LICENSE). The companion manuscript remains under CC BY 4.0 at Zenodo.
