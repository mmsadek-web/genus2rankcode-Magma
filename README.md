# Genus2Rank

Magma code for *Non-isotrivial genus two families with infinitely many fibers of unchanged rank* by Mohammad Sadek and Mohamed Alaa Tawfik.

## Reproducing the computations

Run the following command in the directory containing [verify_g2.m](verify_g2.m).

```sh
magma -b verify_g2.m
```

The script has no external dependencies beyond Magma. The [complete output](magma-output.txt) comes from one run of the entire script in the [University of Sydney Magma calculator](https://magma-maths.org/calc/) with Magma V2.30-1. The calculator reported 13.32 seconds and 32.09 MB. A successful run ends with `ALL MAGMA CHECKS PASSED.`

The SHA-256 digest of the script used for this run is `018365691a6ed06161bc0173ebf36fdf844211200304bd6e6a0a5d24d589e1a9`.

## Computations in the paper

The output follows the numbering of the families in the paper. For each Jacobi sign, the script prints the rows and columns to delete from the reduced matrix to obtain a minor of determinant one. Indices start at 1.

| Family | Prime | Order of minor | Selmer dimension | Density in Remark 7.2 |
| --- | ---: | ---: | ---: | ---: |
| F₀ | 179 | 31 | 4 | 1/32 |
| F₁ | 53 | 30 | 5 | 1/8 |
| F₂ | 73 | 29 | 6 | 1/16 |

| Reference | Computation |
| --- | --- |
| Sections 3 and 4, Remark 5.7, Proposition 6.3 | Models, symmetry section, conic, valuation patterns, ratios of differences and change of sign |
| Remark 6.7 | Search over 1,550 symmetric sets with nonzero entries of absolute value at most 45 |
| Proposition 7.1 and Remark 7.2 | Two constructions of the Selmer matrix, bases, minors, dimensions at infinity and all 32 characters for both signs |
| Proposition 7.3 and Remarks 7.4–7.5 | Orders of the reductions at 11, 17 and 29 and the common model at infinity |
| Section 7.3 and Corollary 1.1(b) | Local calculations at 23 |
| Corollary 8.8 | Three bisections and their parametrizations |
| Lemmas 8.9–8.10 and Corollary 8.11 | Two bisections, the seven Kummer images and four collisions at T = 94/13 |

## Citation

M. Sadek and M. A. Tawfik (2026). *Genus2Rank* (version v1.0.1) [Magma code]. Zenodo. [https://doi.org/10.5281/zenodo.25212206](https://doi.org/10.5281/zenodo.25212206)

The [GitHub release](https://github.com/mmsadek-web/genus2rankcode-Magma/releases/tag/v1.0.1) contains the same script and transcript.
