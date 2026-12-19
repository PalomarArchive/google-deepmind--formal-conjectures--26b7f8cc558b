# Written on the Wall II (WOWII) Conjecture #169

Complete, unconditional Lean 4 formalization of **Written on the Wall II (WOWII) Conjecture #169** matching
`google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture169.lean`) verbatim.

## Authors

- **Wen Xia** (Abbey Park High School)
- **Yingshi Gu** (United World College of South East Asia)
- **Youming Liu**

## Main Theorem

- `WOWII169.Palomar.conjecture169` (`Challenge.lean` / `Solution.lean`)
- Axioms: `[propext, Classical.choice, Quot.sound]` only (0 `sorry` in `Solution.lean` and `WOWII169/Proof.lean`, 0 `native_decide`).
- Verified with Lean 4.37.0 + Mathlib (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) and `lake comparator`
  (`Lean default`, `nanoda`, `con-ron` — 11754 declarations verified).

## Build & Verify

```bash
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```

Comparator config: `comparator-wowii169.json` (distinct registration identity on `realyoumingliu/formal-conjectures`).
