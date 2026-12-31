# A Lean proof of Hermite–Gabor descent in dimension 25

**Abhinav Nigam** · [Paper on Hexagon](https://hexagonmath.org/2612.11557) · [Software DOI](https://doi.org/10.5281/zenodo.25808635) · [Original Gabor project](https://github.com/AbhinavNigam123/finite-gabor-windows)

In dimension 25, the finite Hermite window is the nearest orthonormal Gabor generator to the discrete oscillator ground state. It fails to minimize time–frequency difference energy even locally. Changing eight Zak phases gives a better window in every neighborhood while preserving reality, both Fourier symmetries and the value at sample zero.

This repository formalizes the finite counterexample in Theorem 1.1 of [*Optimal Gabor windows and the failure of the finite Balian–Low minimization conjecture*](https://hexagonmath.org/2612.11557). The statement gives explicit bounds on both the energy improvement and the distance moved.

**Lean 4.37.1** · [Statement](Challenge.lean) · [Proof](Solution.lean) · [Comparator configuration](comparator.json) · [Provenance](formalization.yaml)

## What `Window.strictDescent` says

Use 25 complex samples with counting norm and cyclic indices. Let $D$ be the forward difference, $F_-$ the unitary negative Fourier transform and $E(x)=\lVert Dx\rVert^2+\lVert DF_- x\rVert^2$. The theorem gives a unique strictly positive real unit vector $g$ minimizing this energy among all complex unit vectors.

The Zak transform $Z$ groups samples $m+5b$ and takes the unitary negative Fourier transform in $b$. It is a bijection preserving squared distances. The 25 translations and modulations in steps of five form an orthonormal basis precisely when every Zak coefficient has modulus $1/5$. The proof checks both orthonormality and spanning. All entries of $Zg$ are nonzero. Replacing their moduli by $1/5$ gives the unique nearest generator $p$.

Set $s=1$ on the quarter-turn orbit of $(1,2)$ modulo five, $s=-1$ on its reflection in the second coordinate and $s=0$ elsewhere. For every real $t$ there is a generator $w_t$ with

$$
Zw_t=Zp\,\frac{1+i s t}{1-i s t},\qquad 25\lVert w_t-p\rVert^2=\frac{32t^2}{1+t^2}.
$$

Both $p$ and $w_t$ are real, fixed by the two unitary Fourier transforms and equal to $1/\sqrt{5}$ at sample zero. For $0<t\le 1/100$ the theorem gives $25(E(p)-E(w_t))>2t$. Hence every positive Euclidean radius admits a distinct feasible improvement even with those restrictions. The nearest-point comparison itself ranges over all orthonormal Gabor generators for these lattice steps.

## Scope and related work

- I first released the [preliminary manuscript and code on 27 December 2026 UTC](https://github.com/AbhinavNigam123/finite-gabor-windows/releases/tag/v1.0.0). The [nonstationarity result in the manuscript](https://github.com/AbhinavNigam123/finite-gabor-windows/blob/v1.0.0/math/hermite.tex#L88-L90) covers every odd side $d \ge 5$. The original Lean proof verified a one-site change at $d=5$. This later [eight-site formalization](https://github.com/AbhinavNigam123/hermite-gabor-25-lean/releases/tag/v1.0.0) has its own release history.
- The digest in [formalization.yaml](formalization.yaml) identifies the working manuscript *A Hermite–Gabor counterexample in dimension 25*. The proof uses certified inequalities. The derivative argument, Theorems 1.2–1.5 of the revised preprint and historical attribution lie outside the checked statement.
- The comparison uses [Bowman, Conjecture 3.6(ii) and (3.7)](https://dl.uncw.edu/etd/2016-2/bowmank/kylebowman.pdf#page=37), taking the distinct atoms in each index and the unitary Fourier convention. The source comparison is a mathematical interpretation outside the checked statement. [Park's relative asymptotic theorem](https://arxiv.org/abs/2612.12331v1) is compatible with failure of local minimality at a fixed dimension.
- [Kangsu Kim's 29 December 2026 release](https://github.com/karma012382/finite-hermite-gabor-noncritical-lean4/releases/tag/v1.0.0) gives a different proof for odd sides at least five. [Kim's revised paper and code](https://doi.org/10.5281/zenodo.25776963) give quantitative phase estimates. The theorem checked here fixes $d=5$ and gives the symmetric path and bounds above.

## Checking the formalization

The two roots share the mathematical statement. The challenge is stated separately and contains one intentional proof placeholder. It was informed by prior work. The solution imports the substantive development under [Hermite25](Hermite25) and does not import the challenge. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

With Lean 4.37.1, the dependencies in [lake-manifest.json](lake-manifest.json) and a compatible Comparator installation, use a clean checkout and run

```sh
lake build Solution
lake comparator --config=comparator.json --paranoid --json
```

Check the selected theorem, the statement comparison and the individual kernel reports. The local checks on these proof inputs included rejection of a deliberately strengthened target. A targeted replay succeeded. An earlier full unfiltered export did not finish. The manual GitHub Actions workflow invokes the pinned full Palomar preflight. It does not submit or register the project.

## Contributions and license

I directed this research. OpenAI Codex agents contributed substantially to discovery, proof design, writing, the formal specification, implementation, debugging and internal review. No independent human verification is claimed. The [MIT license](LICENSE) covers this repository. Referenced papers and external dependencies retain their own terms.
