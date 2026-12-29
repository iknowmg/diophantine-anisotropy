# Diophantine definability of anisotropic diagonal forms over global fields

This repository formalizes the diagonal coefficient statement of Hu’s Theorem 1.3 in **Lean 4.36.0**. The two main theorems cover every dimension over number fields and global function fields of odd characteristic.

**Paper by Guang Hu** · [Published article in Acta Arithmetica](https://doi.org/10.4064/aa240724-7-9) · [arXiv:2401.00537](https://arxiv.org/abs/2401.00537) · [Preprint PDF](https://arxiv.org/pdf/2401.00537)

## Main result

Fix a field $K$ as above and a natural number $m$. Which tuples of nonzero coefficients give a diagonal quadratic form whose only zero over $K$ is the zero vector?

$$
A_m(K) = \left\{a\in (K^\times)^m \mid
\forall x\in K^m,\quad \sum_{i=1}^{m}a_i x_i^2=0\implies x=0\right\}.
$$

The formalization proves that $A_m(K)$ is Diophantine. There are a natural number $n$ and a polynomial $P$ over $K$ such that

$$
a\in A_m(K) \iff \exists z\in K^n,\quad P(a,z)=0.
$$

The polynomial and the number of witnesses may depend on $K$ and $m$. See [ActaBinary.lean](Acta/NumberField/ActaBinary.lean) for the precise definitions.

## Reading the proof

Start with [Acta.lean](Acta.lean). It imports both main results, displays their types and prints their axiom dependencies.

| Dimension | Number fields | Function fields |
| --- | --- | --- |
| 2 | [Nonsquares](Acta/NumberField/ActaBinary.lean) | [Nonsquares](Acta/FunctionField/ActaFunctionBinary.lean) |
| 3 | [Quadratic non-norms](Acta/NumberField/ActaThree.lean) | [Quadratic non-norms](Acta/FunctionField/ActaFunctionTernary.lean) |
| 4 | [Local obstructions](Acta/NumberField/ActaFour.lean) | [Common place criterion](Acta/FunctionField/FQLocal.lean) and [polynomial encoding](Acta/FunctionField/FQEncode.lean) |
| 5 and above | [Real places](Acta/NumberField/ActaNumberField.lean) | [Isotropy by coefficient counting](Acta/FunctionField/FunctionHigh.lean) |

The two theorems below combine these cases with dimensions zero and one.

| Theorem | Scope |
| --- | --- |
| [Acta.main_number_field](Acta/NumberField/ActaNumberField.lean) | Finite extensions of the rationals |
| [Acta.main_function_field](Acta/FunctionField/ActaFunctionFour.lean) | Finite extensions of F(t) for finite F of odd characteristic |

## Build and check

Install Git and [elan](https://github.com/leanprover/elan). Start with a fresh checkout.

```sh
git clone https://github.com/iknowmg/diophantine-anisotropy.git
cd diophantine-anisotropy
lake exe cache get
lake build Acta
lake env lean Acta.lean
lake env lean docs/Verify.lean
```

The cache command downloads the Mathlib cache. The build also compiles a substantial part of Nyll. Allow time and disk space for the first build. Keep the committed manifest and Lean 4.36.0 toolchain.

[Acta.lean](Acta.lean) checks both theorem signatures and prints their axiom dependencies. [Verify.lean](docs/Verify.lean) checks both results against the original definitions and fails if either uses an additional axiom. The expected list for each is `[propext, Classical.choice, Quot.sound]`.

See the Chinese proof notes on [the main results](docs/ActaProof.md) and [the function field non-norm construction](docs/FunctionFieldTernary.md).

## Repository layout

- [Acta/NumberField](Acta/NumberField) contains the number field results and the prime-selection arguments.
- [Acta/FunctionField](Acta/FunctionField) contains the function field results, including the descent and approximation steps.
- [Acta/LocalTheory](Acta/LocalTheory) contains local norm, valuation and Hilbert pairing arguments.
- [Acta/Diophantine](Acta/Diophantine) contains reductions and polynomial encodings.
- [vendor](vendor) contains the two bundled source trees and their licenses.

Lake maps each library to its source directory in [lakefile.toml](lakefile.toml). Existing import names are preserved. For example, use `import Acta` for the two main results. The build target is their transitive dependency graph. It does not check every unrelated module under vendor.

## Mathematical references

1. Guang Hu, [Anisotropy of quadratic forms over global fields of characteristic ≠ 2 is diophantine](https://doi.org/10.4064/aa240724-7-9), *Acta Arithmetica* **225** (2026), 101–125. See also [Theorem 1.3 in the preprint](https://arxiv.org/pdf/2401.00537). The Lean formulation uses nonzero diagonal coefficients.
2. Kirsten Eisenträger and Travis Morrison, [Universally and existentially definable subsets of global fields](https://arxiv.org/abs/1609.09787), §4.1. See [EM18.lean](Acta/NumberField/EM18.lean) for the formulation used in the number field argument.
3. Jennifer Park, [A universal first order formula defining the ring of integers in a number field](https://arxiv.org/abs/1202.6371), especially 3.21–3.22. See [Park42.lean](Acta/NumberField/Park42.lean) for the prime-selection argument.

## Sources and attribution

The Acta development ports and extends the original Acta formalization. Lean proof development and packaging were assisted by OpenAI Codex.

- [Nyll / ClassFieldTheory](https://github.com/n-yamaguchi-0729/ClassFieldTheory/tree/dd6dad148c10d51f94b4d1972d89a4fcaff89314) is included under [Apache 2.0](vendor/LICENSE-Nyll). The Lake package retains the upstream name Nyll and uses Acta as its default target. See also the attribution files within Nyll.
- [Chebotarev density](https://github.com/CBirkbeck/chebotarev-density/tree/fe287162bb1c69b67df7b17c6aaba5ebc745d3af) is included under [Apache 2.0](vendor/LICENSE-Chebotarev), with adaptations for Lean 4.36.0.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) is fetched by Lake.

The bundled licenses apply to their respective third-party sources. No separate license is specified here for the Acta-specific files.
