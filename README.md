# On Sun's 24-Conjecture for Restricted Sums of Four Squares

[![Formal Verification, C Suite & Manuscript Build](https://github.com/zxc676767/sun-24-conjecture/actions/workflows/verify.yml/badge.svg)](https://github.com/zxc676767/sun-24-conjecture/actions/workflows/verify.yml)
[![Lean 4.37.1 + Mathlib4](https://img.shields.io/badge/Lean-4.37.1%20%2B%20Mathlib4-blue)](lean/)
[![C99 Verification Suite](https://img.shields.io/badge/C%20Verifiers-31%20programs%20(-Werror)-success)](code/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

This repository contains the complete `amsart` LaTeX manuscript ([`main.tex`](main.tex), **4,599 lines**, **68 pages**), a **zero-`sorry`, zero-custom-axiom, zero-`native_decide` Lean 4 + Mathlib4 (`v4.37.1`)** formalization (**6,490 lines** across 7 modules, root aggregator, and standalone zero-import core-Lean file [`FormalProofs.lean`](FormalProofs.lean), **229 proved theorems & lemmas**, **94 compile-time `#guard_msgs in #print axioms` checks**, **0 warnings**), and the complete **31-program standard C verification suite** ([`code/`](code/), compiling with zero warnings under `gcc -O2 -Wall -Wextra -Werror -lm`) for the paper:

> **On Sun's $24$-conjecture for restricted sums of four squares: local solvability, almost all integers, a Chen-type theorem, and the critical divisor problem**

---

## Problem Statement (Z.-W. Sun's 24-Conjecture, OEIS A281976)

Lagrange's four-square theorem states that every $n \in \mathbb{N} = \{0, 1, 2, \dots\}$ can be written as $n = x^2 + y^2 + z^2 + w^2$ ($x, y, z, w \in \mathbb{N}$). Z.-W. Sun conjectured (`OEIS A281976`) that one can additionally require **both $x$ and $x + 24y$ to be perfect squares**.

Parametrizing $x = a^2$ and $x + 24y = b^2$ ($b \ge a \ge 0$, $24 \mid b^2 - a^2$), the conjecture asks whether $n - s(a, b)$ is a sum of two squares for some admissible pair $(a, b)$, where
$$576\,s(a, b) = Q(a, b) := b^4 - 2a^2 b^2 + 577a^4 = (b^2 - a^2)^2 + (24a^2)^2 = N_{\mathbb{Q}(i,\sqrt{1+24i})/\mathbb{Q}}\bigl(b - \sqrt{1+24i}\,a\bigr)$$
is an incomplete binary quartic norm form attached to $\mathbb{Q}(i, \sqrt{1+24i})$.

---

## Summary of Main Unconditional & Structural Results

1. **Global Uniqueness of $+24$, Local Solvability, Five Squares, and $2 \times 10^{13}$ ($2000\times$) Verification (`Theorems 1.2–1.4`, `3.1–3.7`)**:
   - **Global uniqueness of $c = 24$ in $\mathbb{Z} \setminus \{0\}$ (`Theorem 3.7`)**: Among all generalized conditions "$x$ and $x + c y$ are squares" ($c \in \mathbb{Z} \setminus \{0\}$), negative shifts fail at $n = 7$ ($c \le -2$) or $n = 23$ ($c = -1$), only $c \in \{24, 120\}$ represent $\{7, 12, 23, 44, 76, 79\}$ (proved via $2$-Selmer rank $0$ on three elliptic curves, Fermat's $X^4 - Y^4 = Z^2$, Matveev's linear-forms-in-logarithms bound, and certified $126$-digit Baker–Davenport reduction), and $c = 120$ fails at $n = 184$.
   - **Five squares (`Theorem 3.3`)**: Holds for all $n \in \mathbb{N}$ with $(x, y) \in \{(0,0), (1,0), (1,1)\}$, and with five *strictly positive* squares if and only if $n \notin \mathcal{E}_5^+ = \{0,1,2,3,4,6,7,9,10,12,15,18,25,30,33,42,57\}$ ($17$ exceptions).
   - **$2 \times 10^{13}$ verification (`Theorem 1.3`, `§4`)**: Verified for all $n$ with $16$-free part $\le 2 \times 10^{13}$ ($2000\times$ Hou's $10^{10}$ bound), and for strictly positive four squares $x, y, z, w \in \mathbb{Z}_{>0}$ outside $55$ primitive exceptions $\mathcal{E}_{4,\mathrm{prim}}^+ \subset [1, 3832]$ across $1.875 \times 10^{13}$ integers ($16 \nmid n$) and $3\,803\,358$ distinct shifts (record shift index `622` at $n = 16\,993\,355\,084\,312 = 100^2 + 744^2 + 2\,860\,526^2 + 2\,968\,290^2$).
   - **Core-dimension dichotomy & Hasse-principle failure of the untwisted twin (`Propositions 3.9, 3.11`)**: Single-condition refinements have ternary core $r = 3$, whereas Sun's 24-conjecture has binary core $r = 2$ (and symmetric $4$-tensor $\mathcal{T}_Q$ ranks $\mathrm{rk}_{\mathrm{sym},\mathbb{C}} = \mathrm{rk}_{\mathrm{sym},\mathbb{R}} = 3$, $\mathrm{rk}_{\mathrm{sym},\mathbb{Q}} = 4$, $\mathrm{sr}_F = \mathrm{pr}_F = \mathrm{gr} = 2$); its untwisted twin $n = a^4 + c^4 + z^2 + w^2$ is everywhere locally solvable yet fails globally on $16^k \cdot \{23, 44, 71, 79, 184, 519, 599, 4024\}$.

2. **Explicit Jacobian $\mathbb{Q}$-Isogeny, All-Moduli Type I Level $1/3$, and Chen-Type / $P_4$ Theorems (`Proposition 2.3`, `Theorems 1.5–1.6`, `7.4`)**:
   - **Jacobian modularity (`Proposition 2.3`)**: $\mathrm{Jac}(\overline{C}_n) \sim_{\mathbb{Q}} E_1^{(n)} \times E_2^{(n)} \times E_3^{(n)}$ splits into two $\mathbb{Z}[i]$-CM elliptic curves and the quadratic twist by $n$ of the non-CM minimal elliptic curve $E_{3,\min}^{(1)} : y^2 + xy = x^3 - 9x$ of conductor $1731 = 3 \cdot 577$, proving $\mathrm{GL}_2$-automorphy of $L(s, \overline{C}_n/\mathbb{Q})$.
   - **All-moduli Type I level $n^{1/3-\varepsilon}$ & almost-prime theorems (`Theorems 1.5–1.6`)**: $p$-adic stationary phase and scaling unwinding yield level $n^{1/3-\varepsilon}$ across *all* integers coprime to $2 \cdot 3 \cdot 577$ (proving Hypothesis $\tau_\chi$ unconditionally for $D \le n^{1/3-\varepsilon}$), producing $\gg \sqrt{n}/\sqrt{\log n}$ representations where $n - s(a,b)$ is either in $\Sigma_2$ or $k p q$ ($k \in \Sigma_2$, $p, q \equiv 3 \pmod 4$, $p \ge n^{1/3-\varepsilon}$), and $\gg \sqrt{n}/((\log n)(\log\log n)^3)$ representations with $\Omega(u) \le 4$ and all prime factors $\ge n^{1/7-\varepsilon}$.

3. **Mean-Square Asymptotic, $O_\varepsilon(N^{3/5+\varepsilon})$ Exceptional Set, and Thin-Shell / Sparse-Additive Theorems (`Theorem 1.7`, `Corollary 1.8`, `Propositions 9.6–9.9`)**:
   - Proves $R(n) \sim \pi\kappa\,\mathfrak{S}(n)\sqrt{n}$ in mean square with variance $O_\varepsilon(N^{11/6+\varepsilon})$, global second moment $\sum_{n \le N} R(n)^2 = \frac{847}{1530}\pi^2\kappa^2\mathcal{C}_{\mathrm{odd}} N^2 + O_\varepsilon(N^{23/12+\varepsilon})$, and via projective K3 Radon correlation bounds and an $A_2$-fold resultant for $3$-full moduli proves $R^+(n) \gg \sqrt{n}/\log\log n$ ($16 \nmid n$) outside $O_\varepsilon(N^{3/5+\varepsilon})$ exceptions.
   - Yields strictly positive representations for almost all primes, short intervals $N^{3/5+\delta}$, progressions $q \le N^{2/5-\delta}$, Piatetski-Shapiro integers ($1 < c < 5/3$) and primes ($1 < c < 243/205$), binary quadratic/cubic forms, $u^2 + v^k$ and shifted Sun values $s(a',b') + v^k$ ($2 \le k \le 9$), $\gg_\varepsilon M^{1-\varepsilon}$ squares $m^2 \le M^2$, and every large $N = p + x^2 + y^2 + z^2 + w^2$ with $0 < x,y,z,w < \sqrt{2}\,N^{21/80}$ (or $\sqrt{2}\,N^{101/464}$ with $\Omega(q) \le 2$, strictly below the $\frac{1}{\sqrt{2}}(N-1)^{1/4}$ positive $5$-square barrier at $N = k^2 + 1$), as well as Waring–Goldbach–Sun representations across all degrees $k \ge 1$.

4. **Critical-Level Reductions, Global Double-Sided BT Optimality, Composite-Modulus K3 Reciprocity, and Exact $\mathrm{Sp}_{12}$ Monodromy (`Theorems 1.9, 11.1, 11.4`, `Propositions 10.4–10.23, 11.2–11.9`)**:
   - Proves global optimality of the double-sided cofactor-switched Brun–Titchmarsh threshold $C_{\mathrm{res},2,\mathrm{crit}}^* = 2.0339736\ldots > 2$ on $[n^{1/3}, n^{0.8734}] \cap \mathcal{P}_3$ across all $\sigma > 3, 1 \le y_0 < \sigma/3$ (`Proposition 10.6`), establishes composite-modulus $d = m q$ progression K3 reciprocity and finite-Fourier cofactor conservation (`Proposition 10.21`), proves $G_{\mathrm{geom}}(\mathcal{F}) = G_{\mathrm{arith}}(\mathcal{F}) = \mathrm{Sp}_{12}$ on $U$ and $\mathrm{Sp}_{12}^m$ on distinct horizontal/vertical lines for every $p \nmid 6 \cdot 577 \cdot n$ (`Theorem 11.4`, `Proposition 11.5`), and proves quaternionic Brandt–Hecke positivity on $S^3$ great-circle tubes (`Proposition 11.9`).

---

## Lean 4.37.1 + Mathlib4 Formalization Architecture

Every theorem in [`lean/`](lean/) and [`FormalProofs.lean`](FormalProofs.lean) is machine-checked with **0 `sorry`s**, **0 custom axioms**, **0 `native_decide`**, and **0 warnings**:

| File / Module | Lines | Theorems / Lemmas | Formalized Mathematical Content |
| :--- | ---: | ---: | :--- |
| [`main.tex`](main.tex) | 4,599 | 79 labeled items | Complete 68-page `amsart` LaTeX manuscript (Sections 1–12 & 61-item bibliography) |
| [`lean/Sun24Conjecture.lean`](lean/Sun24Conjecture.lean) | 9 | — | Root library import aggregating all 7 formalization and audit modules |
| [`lean/Sun24Conjecture/BasicAndScaling.lean`](lean/Sun24Conjecture/BasicAndScaling.lean) | 719 | 37 | Quartic norm form $Q(a,b)$ over `GaussianInt` ($N(1+24i)=577$ prime), admissible bijections, two-way $16$-scaling (`isSun24Rep_mul_sixteen_iff`, `isSun24PosRep_mul_sixteen_iff`), self-iterated shift $16$-divisibility (`sixteen_dvd_sShift_iff`), $t^4$-scaling, and quaternionic reformulation (`Prop. 3.9(iv)`) |
| [`lean/Sun24Conjecture/FiveSquaresAndTwin.lean`](lean/Sun24Conjecture/FiveSquaresAndTwin.lean) | 1,390 | 38 | $\mathbb{Z}_p$ local solvability (`Theorem 3.1`), non-congruence-determinacy of $\Sigma_2$, infinite global Hasse-principle failure family for the untwisted twin (`Set.Infinite {n \| ¬ IsTwinRep n}` across $16^k \cdot \{23,44,71,79,184,519,599,4024\}$), 6-square theorem, $\mathcal{E}_5^+$ exclusions, $[0,1000]$ kernel equivalences, and Legendre 3-square reductions (`Theorem 3.3`) |
| [`lean/Sun24Conjecture/Why24AndJacobian.lean`](lean/Sun24Conjecture/Why24AndJacobian.lean) | 537 | 29 | Sharp generalized shift thresholds ("Why 24?", `Theorem 3.7`: $\forall c \le -2$ fails at $7$, $c=-1$ at $23$, $c=120$ at $184$, uniqueness of $24$), Weierstrass cubic transformations, all three degree-$4$ morphisms onto $E_1^{(n)}, E_2^{(n)}, E_3^{(n)}$, minimal conductor-$1731$ model $E_{3,\min}^{(1)}$, and $j = 433^3/46737 \notin \mathbb{Z}$ (`Prop. 2.3`) |
| [`lean/Sun24Conjecture/LocalClassAndCertificates.lean`](lean/Sun24Conjecture/LocalClassAndCertificates.lean) | 1,577 | 36 | Unconditional pre-sieving local-class theorem modulo $q_0 = 2^8 \cdot 9 \cdot 577 = 1329408$ (`Lemma 7.1`), kernel-verified `IsSun24Rep n` for $n \le 5000$ and iff classification of `IsSun24PosRep n` against the $55$-element set $\mathcal{E}_{4,\mathrm{prim}}^+$ for $1 \le n \le 4000$, $10^{13}$ and $2 \times 10^{13}$ bottleneck witnesses (`7066191428888`, `16993355084312`), and Wu's $P_2$ thin-shell witness beating the $N^{1/4}$ positive $5$-square barrier (`max = 191 < 224` at $10^{10}+1$) |
| [`lean/Sun24Conjecture/TensorAndDispersion.lean`](lean/Sun24Conjecture/TensorAndDispersion.lean) | 626 | 30 | Rational $4$-term and $\mathbb{Q}(\sqrt{-3})$ $3$-term Waring decompositions, $\det \mathrm{Cat}_2(Q) = -5192/27 \ne 0$, $3$-adic apolarity obstruction (`Prop. 3.11`), Weyl differencing & non-vanishing fold quartic (`Prop. 9.2`), inhomogeneous and composite-modulus switched K3 pencil eliminations (`Props. 10.19, 10.21`), 1D fiber factorizations & $L^1$-collapse (`Prop. 10.22`), and mod-$p$ Parseval integrality floor over `ZMod p` (`Prop. 10.23`) |
| [`lean/Sun24Conjecture/ConjectureBridges.lean`](lean/Sun24Conjecture/ConjectureBridges.lean) | 461 | 20 | Zero-`sorry` proof that uniform univariate quartic Bunyakovsky above $5000$ implies Sun's full 24-conjecture $\forall n \in \mathbb{N}$, well-factorable parity closure (`Theorem 10.14`), Hooley $R^*$ exponent bridge & Greaves $P_3$ threshold (`Prop. 10.17`), and top-slice unique $\mathcal{P}_3$ factor + LP dual-measure optimality of $\mathcal{W} \equiv 1/2$ (`Prop. 10.5`) |
| [`lean/Sun24Conjecture/AxiomAudit.lean`](lean/Sun24Conjecture/AxiomAudit.lean) | 378 | 85 `#print axioms` | Compile-time `#guard_msgs in #print axioms` audit across 85 theorems verifying exclusive dependence on `{propext, Classical.choice, Quot.sound}` |
| [`FormalProofs.lean`](FormalProofs.lean) | 793 | 39 (+ 9 `#print axioms`) | Standalone zero-import core-Lean (`v4.37.1`, `Init` only) verification of norm-form identities, two-way $16$-scaling, infinite untwisted-twin Hasse failures, "Why 24?" thresholds, $10^{13}$ & $2 \times 10^{13}$ witnesses, and the $N^{1/4}$ positive $5$-square barrier |

---

## Reproducing All Verifications Locally

### 1. Lean 4.37.1 + Mathlib4 Formal Proof & Kernel Axiom Audit

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.37.1` from [`lean/lean-toolchain`](lean/lean-toolchain)):

```bash
cd lean
lake exe cache get
lake build --wfail
```

### 2. Standalone Zero-Dependency Core-Lean Check

```bash
lean -DwarningAsError=true FormalProofs.lean
```

### 3. Complete 31-Program Ancillary C Verification Suite (`code/`)

See [`code/README.md`](code/README.md) for the theorem-by-theorem index of all **31** standalone C programs (`gcc -O2 -Wall -Wextra -Werror -lm`):

- **Linux / macOS:**
  ```bash
  sh code/verify_all.sh
  ```
- **Windows (PowerShell):**
  ```powershell
  powershell -ExecutionPolicy Bypass -File code\verify_all.ps1
  ```

### 4. Compiling the LaTeX Manuscript

```bash
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

---

## License

Released under the [MIT License](LICENSE).
