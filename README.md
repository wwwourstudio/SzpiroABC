# SzpiroABC

A Lean 4 / Mathlib formalization of the links between the **abc conjecture**, **Szpiro's
conjecture** and Oesterlé's **modified Szpiro conjecture**, via Frey curves.

There is no `sorry`, no `axiom` and no `native_decide` anywhere. Every main theorem depends only
on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and each file ends
with a `#print axioms` line that shows this when the file compiles.

> **Scope.** This proves *implications between* the conjectures. It does **not** prove abc,
> Szpiro or modified Szpiro themselves, which are open problems. They appear only as
> definitions (`Prop`s) and are never assumed to be true.

## What is proved

| Theorem | Statement | File |
|---|---|---|
| `abc_implies_modifiedSzpiro` | abc ⇒ modified Szpiro (Oesterlé) | `AbcToModSzpiro.lean` |
| `modifiedSzpiro_implies_szpiro` | modified Szpiro ⇒ Szpiro | `ModSzpiroToSzpiro.lean` |
| `abc_implies_szpiro` | abc ⇒ Szpiro | `Main.lean` |
| `modifiedSzpiro_implies_abc16` | modified Szpiro ⇒ abc, for triples with `16 ∣ abc` | `FreyToABC.lean` |
| `szpiro_implies_weakABC16` | Szpiro ⇒ abc with exponent 4, for triples with `16 ∣ abc` | `FreyToABC.lean` |
| `frey_semistable` | the Frey curve of a coprime triple is semistable and minimal | `Frey.lean` |
| `main` | all of the above in one statement | `Main.lean` |

### Why the restriction to `16 ∣ abc`

Szpiro and modified Szpiro are stated here for **semistable** curves. When the even term of
`a + b = c` has 2-adic valuation 1, 2 or 3, no twist of the Frey curve is semistable at 2.
Closing that case means stating both conjectures for **all** integral models, with the
conductor's 2-part bounded by `2⁸`. That is the natural next step.

## How the conjectures are stated

Everything is elementary, with no conductor or Néron-model API needed. An integral Weierstrass
model `W` with `Δ ≠ 0` and `gcd(c₄, Δ) = 1` is globally minimal and semistable, and its conductor
is `rad |Δ|`. Every semistable `E/ℚ` has such a model. So the Szpiro conjecture for semistable
curves becomes

```lean
def Szpiro : Prop :=
  ∀ ε > 0, ∃ K > 0, ∀ W : WeierstrassCurve ℤ, SemistableModel W →
    |Δ(W)| ≤ K * (rad |Δ(W)|) ^ (6 + ε)
```

## Layout

```
SzpiroABC.lean                  root module (imports everything)
SzpiroABC/
  Radical.lean                  rad n and its lemmas
  Defs.lean                     ABC, ABC16, WeakABC16, Szpiro, ModifiedSzpiro, SemistableModel
  ModSzpiroToSzpiro.lean        modified Szpiro ⇒ Szpiro
  Frey.lean                     minimal Frey model, Δ, c₄, c₆, semistability, worked example
  FreyNormal.lean               normalizing a triple into Frey form
  AbcToModSzpiro.lean           abc ⇒ modified Szpiro (Oesterlé)
  FreyToABC.lean                (modified) Szpiro ⇒ abc on triples with 16 ∣ abc
  Main.lean                     the combined theorem `main`
single-file/
  SzpiroABC_Single.lean         everything in one file, for live.lean-lang.org
```

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in `lean-toolchain`
(`leanprover/lean4:v4.37.0-rc2`).

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
```

A successful build ends with `Build completed successfully` and prints one
`depends on axioms: [propext, Classical.choice, Quot.sound]` line per main theorem. If any
proof had a gap, `sorryAx` would appear in those lines.

### In the browser

Paste `single-file/SzpiroABC_Single.lean` into <https://live.lean-lang.org>. The modular files
won't work there, because the web editor only supports a single file importing `Mathlib`.

## References

- J. Oesterlé, *Nouvelles approches du "théorème" de Fermat*, Séminaire Bourbaki 694 (1988).
- G. Frey, *Links between stable elliptic curves and certain Diophantine equations* (1986).
- J. Silverman, *The Arithmetic of Elliptic Curves*, §VII.5.
