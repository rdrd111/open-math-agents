# Erdős 20 · A proposed refinement of the sunflower bound

**Research draft for independent review.** [Read the eight-page note](PetalBound.pdf) or [inspect the LaTeX source](PetalBound.tex). The proof of the quantitative refinement is incomplete in Lean. The local verification covers the Fourier construction described below.

For an integer $r\ge 3$, let $M_r(n)$ be the largest size of a family of distinct $n$-element sets with no $r$-sunflower. Write $H=\log_2(2r)$, $L=\log_2(2H)$ and $J=\log_2(2L)$. The note proposes

$$
\log_2 M_r(n) = O(n H^4 L^{3/2}J).
$$

Theorem 1.1 of [OpenAI, *An exponential bound for sunflowers*, November 24, 2026](https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026) gives $O(n H^4 L^{5/2})$. The proposed change reduces this upper bound by a factor of order $L/J$ as $r$ grows.

The original fixed-petal statement has an [existing Lean proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L41-L48) and a [bridge to the exact Erdős 20 statement](https://github.com/pw/erdosproblemaday-verification/blob/bec94207241ce7feb7e67e621914ff75c9977487/20/openai-sunflower-replayed/bridge/Bridge20.lean#L41-L95). This draft concerns the dependence on the number of petals.

## Points for mathematical review

1. **Page 2.** Check that the designated source cancels the phase for every coset and that the same gross cost applies to inconsistent controls.
2. **Pages 3–4.** Check the Gaussian tail estimate for the auxiliary cross-polytope. The full anchors retain every vertex. Only the projected-label test uses the smaller groups.
3. **Pages 5–6.** Check the two extensions to all sites in the mask correction. Their linear cost must fit within the available width margin.
4. **Pages 7–8.** Trace the guard cost through the recurrence, including the split, count, and final mask terms.

## Reproduce the local checks

From this directory use Lean 4.33.1 with Std.

```sh
export LEAN_PATH="$PWD"
lean -o Extension.olean Extension.lean
lean -o Fourier.olean Fourier.lean
lean Audit.lean
leanchecker --fresh -v Extension
leanchecker --fresh -v Fourier
```

[Extension.lean](Extension.lean) proves the squared-distance identity, modular separation and coset indexing. [Fourier.lean](Fourier.lean) proves the normalized character sum for each coset under the stated period and invertibility hypotheses. [Audit.lean](Audit.lean) reports the [axioms](axioms.log). The spectral price, geometry and recursion estimates remain written mathematical arguments.

Run the finite checks with Python 3.10 or later and assertions enabled.

```sh
python3 fourier_test.py
```

The [test](fourier_test.py) evaluates every coefficient in eight small prime-field examples. Removing the compensating phase supplies a negative control. See [finite.log](finite.log) for all 1,341,340 comparisons.

To rebuild the PDF, run `pdflatex -interaction=nonstopmode -halt-on-error PetalBound.tex`.
