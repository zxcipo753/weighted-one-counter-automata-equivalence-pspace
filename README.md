# Equivalence of Weighted One-Counter Automata

Qian Peng and Peiwei Wu · v1.0.2 · December 31, 2026

The manuscript proves a singly exponential distinguishing-word bound over any field. It gives a polynomial-space equivalence algorithm for binary rational weights and for unambiguous one-counter automata and their explicit grammar presentations. Silent transitions are allowed when each word has finitely many successful paths before cancellation.

For language equivalence, undecidability starts at ambiguity two. Equivalence of general unambiguous context-free grammars remains open.

## Build the paper

With a current TeX Live or MacTeX installation, run the following command twice in the directory containing `main.tex` to resolve references.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The source includes all proofs and the bibliography. No external figures, bibliography processor, or input files are needed.

## Run the exact checks

Use Python 3.9 or newer in the same directory. The script uses only the standard library.

```sh
python3 -I -B -W error verify.py
```

The eleven tests exercise the parameter bounds, factor graphs, real-time and silent transitions, singular specialization, characteristic-two deformation, gap coefficients, marked powers, grammar conversion, modular powering, and ambiguity reduction. A successful run ends with `PASS: 11/11 exact tests completed.` These finite checks complement the general proofs in the paper.

## Formalization in Lean 4

The companion archive `weighted-one-counter-automata-equivalence-pspace-lean4-v101.tar.gz` formalizes Theorems 1 and 6, Corollary 2, and Lemmas 3, 4, and 5.

Because the archive uses a flat layout containing its own `README.md` and `SCOPE.md`, unpack it into a dedicated subdirectory to avoid overwriting files in this repository, and pass the `logs` and `Woca.ndjson.xz` arguments to `audit.py` for read-only verification:

```sh
mkdir -p lean4 && tar -xzf weighted-one-counter-automata-equivalence-pspace-lean4-v101.tar.gz -C lean4 && (cd lean4 && sha256sum -c SHA256SUMS && python3 -W error -IB audit.py logs Woca.ndjson.xz)
```

## Citation and license

See `CITATION.cff` for citation details. The manuscript and verifier are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). The full terms appear in `LICENSE`.

## Author contributions and disclosure

Qian Peng and Peiwei Wu conceived the research program, formulated the algorithmic framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
