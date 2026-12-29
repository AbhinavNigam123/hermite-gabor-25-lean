# Hermite–Gabor descent in dimension 25

**Abhinav Nigam** · Lean 4.37.1 · [Statement](Challenge.lean) · [Proof](Solution.lean) · [Comparator configuration](comparator.json) · [Provenance](formalization.yaml)

The orthonormal Gabor generator nearest to the discrete oscillator ground state can be improved in every neighborhood. Here the improvement preserves reality, both Fourier symmetries and the value at the first sample. The distinction is between distance to the ground state and the difference energy of the generator.

## What `Window.strictDescent` says

Use 25 complex samples with counting norm and cyclic indices. Let $D$ be the forward difference, $F_-$ the unitary negative Fourier transform and $E(x)=\lVert Dx\rVert^2+\lVert DF_- x\rVert^2$. The theorem gives a unique strictly positive real unit vector $g$ minimizing this energy among all complex unit vectors.

The Zak transform $Z$ groups samples $m+5b$ and takes the unitary negative Fourier transform in $b$. It is a bijection preserving squared distances. The 25 translations and modulations in steps of five form an orthonormal basis precisely when every Zak coefficient has modulus $1/5$. The proof checks both orthonormality and spanning. All entries of $Zg$ are nonzero. Replacing their moduli by $1/5$ gives the unique nearest generator $p$.

Set $s=1$ on the quarter-turn orbit of $(1,2)$ modulo five, $s=-1$ on its reflection in the second coordinate and $s=0$ elsewhere. For every real $t$ there is a generator $w_t$ with

$$
Zw_t=Zp\,\frac{1+i s t}{1-i s t},\qquad 25\lVert w_t-p\rVert^2=\frac{32t^2}{1+t^2}.
$$

Both $p$ and $w_t$ are real, fixed by the two unitary Fourier transforms and equal to $1/\sqrt{5}$ at sample zero. For $0<t\le 1/100$ the theorem gives $25(E(p)-E(w_t))>2t$. Hence every positive Euclidean radius admits a distinct feasible improvement even with those restrictions. The nearest-point comparison itself ranges over all orthonormal Gabor generators for these lattice steps.

## Scope and related work

- This formalizes Theorem 1.1 of the author's working manuscript *A Hermite–Gabor counterexample in dimension 25*. The manuscript and formal proof developed in parallel. The manuscript is identified by its digest in the metadata. The Lean proof uses certified inequalities. It does not verify the manuscript's derivative argument, any classification of the optimizers or a limiting energy gap.
- The historical [v1.0.0 draft and code](https://github.com/AbhinavNigam123/finite-gabor-windows/releases/tag/v1.0.0) contained a one-site Lean result and a separate eight-site argument on paper. The present formalization extends the earlier work. It has its own release history.
- The comparison uses [Bowman, Conjecture 3.6(ii) and (3.7)](https://dl.uncw.edu/etd/2016-2/bowmank/kylebowman.pdf#page=37), taking the distinct atoms in each index and the unitary Fourier convention. The source comparison is a mathematical interpretation outside the checked statement. [Park's relative asymptotic theorem](https://arxiv.org/abs/2612.12331v1) is compatible with failure of local minimality at a fixed dimension.
- [Kangsu Kim's v1.0.0](https://doi.org/10.5281/zenodo.25734991) reports noncriticality for every odd side at least five. Its [formal scope](https://github.com/karma012382/finite-hermite-gabor-noncritical-lean4/releases/tag/v1.0.0) covers sufficiently large odd sides, with the explicit small cases treated separately. The theorem here fixes the side at five and gives the symmetric path and quantitative bounds above. Novelty remains unestablished.

## Checking the formalization

The two roots share the mathematical statement. The challenge is stated separately and contains one intentional proof placeholder. It was informed by prior work. The solution imports the substantive development under [Hermite25](Hermite25) and does not import the challenge. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

With Lean 4.37.1, the dependencies in [lake-manifest.json](lake-manifest.json) and a compatible Comparator installation, use a clean checkout and run

```sh
lake build Solution
lake comparator --config=comparator.json --paranoid --json
```

Check the selected theorem, the statement comparison and the individual kernel reports. The local checks on these proof inputs included rejection of a deliberately strengthened target. A targeted replay succeeded. An earlier full unfiltered export did not finish. The manual GitHub Actions workflow invokes the pinned full Palomar preflight. It does not submit or register the project.

## Contributions and license

Abhinav Nigam directed this research. OpenAI Codex agents contributed substantially to discovery, proof design, writing, the formal specification, implementation, debugging and internal review. No independent human verification is claimed. The [MIT license](LICENSE) covers this repository. Referenced papers and external dependencies retain their own terms.
