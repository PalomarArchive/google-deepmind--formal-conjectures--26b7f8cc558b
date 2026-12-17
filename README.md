# Written on the Wall II (WOWII) Conjecture #190 — Lean 4 Formalization

Complete, unconditional **Lean 4.37.0 + Mathlib** proof of **Written on the Wall II (WOWII) Conjecture #190** from the Graffiti.pc collection:

> Let $G$ be a connected finite simple graph. If
> $$\frac{L_s(G) + 1}{2} \le \sigma(G),$$
> then $G$ is traceable (contains a Hamiltonian path), where $L_s(G)$ is the maximum number of leaves over all spanning trees of $G$ and $\sigma(G)$ is the second smallest vertex degree (defaulting to $0$ for $|V(G)| \le 1$).

- **Authors**: Xiqiu Yan and Youming Liu
- **Preprint v2 & Archive**: https://doi.org/10.5281/zenodo.25337507 (Concept DOI: https://doi.org/10.5281/zenodo.25140111)
- **Upstream `formal-conjectures` PR**: https://github.com/google-deepmind/formal-conjectures/pull/10726
- **Palomar Submissions**: https://submit.palomar-registry.org/

## Audited Target Statements (`Challenge.lean` / `Solution.lean`)

1. `WOWII190.Palomar.wowii_190_all_connected` — unconditional proof for all connected finite simple graphs (including $|V| = 1$).
2. `WOWII190.Palomar.conjecture190_uncond` — `[Nontrivial V]` formulation matching `WrittenOnTheWallII.GraphConjecture190.conjecture190` in `google-deepmind/formal-conjectures` verbatim.

All 365 Lean modules use Lean's `module` system, contain at most 10,000 physical lines each, use zero `sorry`, zero `native_decide`, and depend solely on `[propext, Classical.choice, Quot.sound]`.

## Verification

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build Challenge Solution
./scripts/verify-comparator.sh
```
