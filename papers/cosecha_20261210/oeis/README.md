# Labelled images in dyadic intervals under the shortcut Collatz map

Omar Javier Said Duran, Independent Researcher. ORCID 0009-0009-1418-2558. Computed 10 December 2026.

## Published preprints

| Preprint | PDF | TeX source | Zenodo |
|---|---|---|---|
| Counting labelled Collatz images in an initial dyadic block | [PDF](bloque-inicial.pdf) | [TeX](bloque-inicial.tex) | [10.5281/zenodo.25075500](https://doi.org/10.5281/zenodo.25075500) |
| The largest labelled Collatz image of a translated dyadic interval | [PDF](maximo-traslaciones.pdf) | [TeX](maximo-traslaciones.tex) | [10.5281/zenodo.25075511](https://doi.org/10.5281/zenodo.25075511) |

Both preprints were published on Zenodo on 11 December 2026 (UTC). The OEIS entries are pending. The five-column file [cortes.txt](cortes.txt) gives the index, the two counts, the least maximizing residue and the summed spans. Run [the direct checker](cotejar_cortes.py) with `--hasta 20` to reproduce it.

## Definitions

Let T(x)=x/2 for even x and T(x)=(3x+1)/2 for odd x, including T(0)=0. The label of x at time k is the ordered pair (Tᵏ(x),s), where s counts the odd inputs among the first k steps. The first index is k=0.

| Column of [terminos.txt](terminos.txt) | Definition |
|---|---|
| 1 | Time k, from 0 through 20 |
| 2 | A(k), number of distinct labels for 0 ≤ x < 2ᵏ |
| 3 | M(k), largest number of distinct labels on any interval of 2ᵏ consecutive nonnegative integers |

Each line of [the first b-file](bloque-inicial-b.txt) and [the second b-file](maximo-traslaciones-b.txt) contains the index and the corresponding term. At k=3, the first block yields seven labels because 4 and 5 share (2,1). The interval 5 through 12 yields eight. At k=20 the counts are 246912 and 246924.

## Why finitely many cuts give the maximum

Set N=2ᵏ. If x in the initial block has label (y,s), the label of x+uN is (y+u·3ˢ,s) for every integer u≥0. For its first k steps the translated orbit has the same parities, by induction on the number of steps. Also 0≤y<3ˢ. This follows by induction on the block length. A label with 0≤y<3ˢ at k gives the two next labels by taking one step from y and from y+3ˢ, with the corresponding odd count carried forward. Each input is at most 2·3ˢ−1. An even input gives a value below 3ˢ. An odd input gives a value below 3ˢ⁺¹. The induction starts with the label (0,0).

Consequently, for a fixed s, distinct aligned source blocks have disjoint ranges of possible labelled outputs. For one label in the initial block let f and l be its first and last positions. An interval of width N starting at residue r modulo N contains the initial block's suffix and the following block's prefix, up to a common translation. It sees a representative of the label in both pieces exactly when f<r≤l. Thus its label count is A(k) plus the number of labels satisfying f<r≤l. Taking the maximum over 0≤r<N gives M(k).

Weaver defined the general supremum Gₕ(m) over intervals of length m at time h. The third column is Gₖ(2ᵏ) in equation (1) of that work. The data give exact finite values for the aligned block and the translated maximum. Related OEIS entries include the count of adjacent agreeing pairs and the count of distinct heights in a dyadic interval. [Weaver, equation (1)](https://rstation.ai/problems/collatz/papers/28/v3) · [A398792](https://oeis.org/A398792) · [A280341](https://oeis.org/A280341)

## Reproduction

Run `python3 -B calcular.py --hasta 20` and compare the three whitespace-separated columns with `terminos.txt`. It builds the next dyadic block by the translation identity and uses the first and last occurrence of each label. The program also checks direct iteration through k=16 and enumerates every translated start residue through k=9. A separate run using direct forward iteration on every input, followed by sorting the triples (terminal value, odd count, start), reproduced both columns for every k through 20. Computation and manuscript preparation used OpenAI Codex under the author's direction.
