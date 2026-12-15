# Lean 4 formalisation

`MAC_LEAN_v4.5.zip` (SHA-256 `0c7f1ced42bc3b9c15c06b5e79d075b267f23a6d89da63ef9ac0861ca5292336`, 292 files) is the formal archive for this paper. The archive name carries the paper version whose statements it was pinned to. Versions 4.6, 4.7 and 4.8 changed no formal statement, so it applies to the current paper unchanged.

- Pins: Lean 4.19.0, Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b.
- 95 checked statements in three Mathlib-only statement files: `ChallengeMAC` (44), `ChallengeMAC2` (28) and `ChallengeMAC3` (23). They include sanity statements that rule out vacuous hypotheses.
- Axioms used: `propext`, `Classical.choice` and `Quot.sound` only.
- Checked by `lean4checker` and by the independent kernel `nanoda`.
- Two clean builds (277 modules) gave byte-identical export streams.
- `REPLAY.md` inside the archive records the replay commands and the expected hashes.

Scope of the replays: every recorded replay ran on Windows, with a single worker and pinned tools, from cached external packages. No native Linux or macOS build was run, and no cold network bootstrap was tested.

Coverage notes: the formal Theorem S also covers q = 0, so it is slightly more general than the paper's statement. The checks establish the formal statements. How well they match the paper's prose was reviewed separately; it is not a machine check.
