<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/IBBS_logo_lockup_on_dark.svg">
  <img src="assets/IBBS_logo_lockup.svg" alt="IBBS" height="56">
</picture>

# Exact independence thresholds for quantum plus-one unforgeability

**Michael Weldon** · Ibuildbots LLC, Research & Development · ORCID [0009-0001-6119-0560](https://orcid.org/0009-0001-6119-0560)

Paper, formal proofs and verification files for the preprint (version 4.8). IACR ePrint: *link added on posting*.

**AI-use designation (IACR policy): Predominantly AI-generated work.** The results, proofs, computations and formal proofs were produced predominantly by AI systems from more than one vendor, under the author's direction. The author takes full responsibility. No human referee has checked the proofs yet. See the paper's section "AI use, verification and attribution".

## What the paper shows
A MAC key is a function F: X → Y drawn from a distribution p, where Y is a finite abelian group of order m. An adversary makes q quantum signing queries and must output q+1 valid message–tag pairs (plus-one unforgeability).
- **Theorem W.** For every q ≥ 1 and *every* (2q+1)-wise independent p, the optimal success probability is exactly the random-function value u_q = 1 − (1 − 1/m)^{q+1}. This answers the Boneh–Zhandry question for q = 1 (3-wise independence suffices).
- **Theorem B.** The threshold is exact: every exactly-2q-wise subgroup or coset family exceeds u_q. This follows from Zhandry's exact formula for subgroup oracles; the paper gives an explicit witness count.
- **Theorems L\*_q and C.** With N classical verification queries, post-signing or arbitrarily interleaved, the success probability is at most min{1, K_q (N − q)_+ / m} with K_q = 4, 18, 110, 882, … at the same (2q+1)-wise level. That level does not grow with N.
- **Theorem S.** Degree 2q+1 is sharp for every bound linear in N/m.

## Contents
| Path | What it is |
|---|---|
| `paper/` | PDF and LaTeX source (pdflatex, 3 passes, standard packages) |
| `supplement/verify_MAC_v4.5_math.py` | Finite exact checks of the printed arithmetic. Python standard library only; exits with status 1 on any failure. |
| `supplement/logs/` | Stored computation logs R80–R84 cited in the paper, byte for byte as produced, with `SHA256SUMS_logs.txt` |
| `lean/` | Lean 4 formalisation (95 checked statements, listed in the paper's "Formal verification" section), with replay script |
| `SHA256SUMS` | Hashes of every file above |

## Verify
```bash
sha256sum -c SHA256SUMS
python3 -I supplement/verify_MAC_v4.5_math.py        # expected last line: ALL CHECKS PASS
(cd supplement/logs && sha256sum -c SHA256SUMS_logs.txt)
# Lean: see lean/README.md (Lean 4.19.0, Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b)
```
The Python checks support the proofs and do not replace them. The formal proofs cover every labelled result except the COMPUTED items and the cited printed results.

## Licence
Code: MIT (see `LICENSE`). Paper: CC BY 4.0.
