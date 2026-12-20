# Written on the Wall II (WOWII) Conjecture #157

Complete, unconditional Lean 4 formalization of **Written on the Wall II (WOWII) Conjecture #157** matching
`google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture157.lean`) verbatim.

## Authors

- **Isabella Yin** (Tsinghua International School)
- **Amelia Geng** (Lower Canada College)
- **Youming Liu**

## Main Theorem

- `WOWII157.Palomar.conjecture157` (`Challenge.lean` / `Solution.lean`)
- Axioms: `[propext, Classical.choice, Quot.sound]` only (0 `sorry` in `Solution.lean` and `WOWII157/Proof.lean`, 0 `native_decide`).
- Verified with Lean 4.37.0 + Mathlib (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`) and `lake comparator`
  (`Lean default`, `nanoda`, `con-ron` — 13182 declarations verified).

## Build & Verify

```bash
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```

Comparator config: `comparator-wowii157.json` (distinct registration identity on `realyoumingliu/formal-conjectures`).
