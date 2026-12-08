# Erdős Problem #12 (Part iii) — Divisibility-Avoiding Sets & Dyadic Harmonic Barriers

Constructive **Lean 4.36.0 (`Init`-only, `0 sorry`, `0 Classical.choice`, `0 Mathlib`, `-DwarningAsError=true`)** formalization and **AST-pure zero-float exact-$\mathbb{Z}/\mathbb{Q}$ verification suite** (`16/16` SHA-256 certificates `C01–C16`, `77/77 pytest`) for **Erdős Problem #12 (Part iii)** (`Erdos12.erdos_12.parts.iii.R1.H2`):

> Let $A \subset \mathbb{N}$ contain no distinct $a, b, c \in A$ with $b, c > a$ and $a \mid (b + c)$. Must $\sum_{n \in A} \frac{1}{n} < \infty$?

---

## Key Verified Results

1. **Exact Small-Anchor Collapse & Scale Invariance (`Init`-only Lean 4.36.0):**
   - `isGood_scale_iff`: For every $d \ge 1$, $d \cdot A$ avoids $a \mid (b + c)$ iff $A$ does.
   - `one_in_good_no_pair`: $1 \in A \implies |A| \le 2$, sharp harmonic maximum $H([1,2]) = 3/2$.
   - `two_in_good_no_third_above`: $2 \in A$ and $1 \notin A \implies |A \cap (2,\infty)| \le 2$ (at most 1 even and 1 odd), sharp harmonic maximum $H([2,3,4]) = 13/12$.
2. **Exact Intra-Dyadic $3a = b + c$ Reduction & Upper-$\frac{2}{3}$ Density Constructions:**
   - `intra_dyadic_div_iff_three_mul`: On any dyadic interval $[N, 2N)$, $a \mid (b + c)$ with $a < b, c$ is **equivalent** to $b + c = 3a$.
   - `upper_third_dyadic_isGood`: Every contiguous upper block $[L, 2N-1]$ with $3L \ge 4N - 2$ has $0$ internal violations (density $\ge 2/3$, single-block harmonic limit $\ln(3/2) \approx 0.405465$ verified in `C14`), and every prefix $[L, N]$ with $3L \ge 2N$ is `IsGood` (`C05`).
3. **Self-Locking CRT Residue Cascade & Shifted-Sylvester Sequence:**
   - Greedy cascades on $[3..1000]$ (`C07`, `26` elements, $H \approx 1.098831$) lock `100%` of elements $\ge 31$ into $7 \pmod{12}$ while surviving only $\{0,1,2,3\} \pmod 7$ (at most `1` multiple of `7`: `91`), and coprime-moduli CRT density shrinks as $\prod (p-1)/(2p) = 25{,}920 / 86{,}822{,}723$ across the first `10` primes $\ge 3$ (`C12`).
   - `sylSeq_infinite_isGood`: Explicit constructive proof in Lean 4.36.0 that $a_0 = 3$, $a_{n+1} = 1 + \prod_{i \le n} a_i$ (`3, 4, 13, 157, 24493, ...`) is unconditionally `IsGood` ($a_j + a_k \equiv 2 \not\equiv 0 \pmod{a_i}$).

## Layout

- `lean/Erdos12Divisibility.lean` & `lean/AuditAxioms.lean` (`28` theorems, `0 sorry`, `0 Classical.choice`, `0 Mathlib`)
- `scripts/verify_erdos12.py` (`C01–C16` + `MANIFEST.json`, `0` floats, `0 ast.Div`)
- `tests/test_adversarial.py` (`77/77 pytest`)
- `scripts/generate_figures.py` (`3` 300-DPI PNGs in `figures/`)
- `paper/main.tex` & `paper/main.pdf` (`4` pages, `0` log hits)
