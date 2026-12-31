# On Sun's 24-Conjecture for Restricted Sums of Four Squares

[![Formal Verification, C Suite & Manuscript Build](https://github.com/zxc676767/sun-24-conjecture/actions/workflows/verify.yml/badge.svg)](https://github.com/zxc676767/sun-24-conjecture/actions/workflows/verify.yml)
[![Lean 4.37.1 + Mathlib4](https://img.shields.io/badge/Lean-4.37.1%20%2B%20Mathlib4-blue)](lean/)
[![C99 Verification Suite](https://img.shields.io/badge/C%20Verifiers-41%20programs%20(-Werror)-success)](code/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

This repository contains the complete `amsart` LaTeX manuscript ([`main.tex`](main.tex), **8,136 lines**), a **zero-`sorry`, zero-custom-axiom, zero-`native_decide` Lean 4 + Mathlib4 (`v4.37.1`)** end-to-end paper formalization (**25,073 lines** across **15 library modules**, root aggregator [`lean/Sun24Conjecture.lean`](lean/Sun24Conjecture.lean), and standalone zero-import core-Lean file [`FormalProofs.lean`](FormalProofs.lean), **651 proved theorems & lemmas**, **344 compile-time `#guard_msgs in #print axioms` kernel checks**, **0 warnings** — see [`lean/README.md`](lean/README.md) for the complete section-by-section formal verification matrix), and the complete **41-program standard C verification suite** ([`code/`](code/), compiling with zero warnings under `gcc -O2 -Wall -Wextra -Werror -lm`) for the paper:

> **On Sun's $24$-conjecture for restricted sums of four squares: local solvability, almost all integers, a Chen-type theorem, and the critical divisor problem**

---

## Problem Statement (Z.-W. Sun's 24-Conjecture, OEIS A281976)

Lagrange's four-square theorem states that every $n \in \mathbb{N} = \{0, 1, 2, \dots\}$ can be written as $n = x^2 + y^2 + z^2 + w^2$ ($x, y, z, w \in \mathbb{N}$). Z.-W. Sun conjectured (`OEIS A281976`) that one can additionally require **both $x$ and $x + 24y$ to be perfect squares**.

Parametrizing $x = a^2$ and $x + 24y = b^2$ ($b \ge a \ge 0$, $24 \mid b^2 - a^2$), the conjecture asks whether $n - s(a, b)$ is a sum of two squares for some admissible pair $(a, b)$, where
$$576\,s(a, b) = Q(a, b) := b^4 - 2a^2 b^2 + 577a^4 = (b^2 - a^2)^2 + (24a^2)^2 = N_{\mathbb{Q}(i,\sqrt{1+24i})/\mathbb{Q}}\bigl(b - \sqrt{1+24i}\,a\bigr)$$
is an incomplete binary quartic norm form attached to $\mathbb{Q}(i, \sqrt{1+24i})$.

---

## Summary of Main Unconditional & Structural Results

1. **Global Uniqueness of $+24$, Local Solvability, Unconditional Five Squares, and $2 \times 10^{13}$ ($2000\times$) Verification (`Theorems 1.2–1.4`, `3.1–3.7`)**:
   - **Global uniqueness of $c = 24$ in $\mathbb{Z} \setminus \{0\}$ (`Theorem 3.7`, formalized in `Why24Complete.lean` & `Why24DescentAndBD.lean`)**: Among all generalized conditions "$x$ and $x + c y$ are squares" ($c \in \mathbb{Z} \setminus \{0\}$), negative shifts fail at $n = 7$ ($c \le -2$) or $n = 23$ ($c = -1$), only $c \in \{24, 120\}$ represent $\{7, 12, 23, 44, 76, 79\}$ (with **100% unconditional elementary $2$-descent infinite descents** eliminating all three elliptic families $R_1, R_2, R_3$, Fermat's $X^4 - Y^4 \ne Z^2$ infinite descent, complete Fermat/Lagrange classification of all $6$ Pell orbits, Matveev's 3-logarithm bound, and **kernel-certified rational-interval Baker–Davenport reduction** `2 × 10^{18} → m ≤ 22 → c ∈ {24, 120}`), and $c = 120$ fails at $n = 184$.
   - **Five squares & single condition (`Theorems 3.3–3.4`, proved unconditionally from scratch in Lean 4 via Legendre's 3-square theorem)**: Holds for all $n \in \mathbb{N}$ with $(x, y) \in \{(0,0), (1,0), (1,1)\}$, and with five *strictly positive* squares if and only if $n \notin \mathcal{E}_5^+ = \{0,1,2,3,4,6,7,9,10,12,15,18,25,30,33,42,57\}$ ($17$ exceptions).
   - **$2 \times 10^{13}$ verification (`Theorem 1.3`, `§4`)**: Verified for all $n$ with $16$-free part $\le 2 \times 10^{13}$ ($2000\times$ Hou's $10^{10}$ bound), and for strictly positive four squares $x, y, z, w \in \mathbb{Z}_{>0}$ outside $55$ primitive exceptions $\mathcal{E}_{4,\mathrm{prim}}^+ \subset [1, 3832]$ across $1.875 \times 10^{13}$ integers ($16 \nmid n$) and $3\,803\,358$ distinct shifts (record shift index `622` at $n = 16\,993\,355\,084\,312 = 100^2 + 744^2 + 2\,860\,526^2 + 2\,968\,290^2$).
   - **Core-dimension dichotomy & Hasse-principle failure of the untwisted twin (`Propositions 3.9, 3.11`)**: Single-condition refinements have ternary core $r = 3$, whereas Sun's 24-conjecture has binary core $r = 2$ (and symmetric $4$-tensor $\mathcal{T}_Q$ ranks $\mathrm{rk}_{\mathrm{sym},\mathbb{C}} = \mathrm{rk}_{\mathrm{sym},\mathbb{R}} = 3$, $\mathrm{rk}_{\mathrm{sym},\mathbb{Q}} = 4$, $\mathrm{sr}_F = \mathrm{pr}_F = \mathrm{gr} = 2$); its untwisted twin $n = a^4 + c^4 + z^2 + w^2$ is everywhere locally solvable yet fails globally on $16^k \cdot \{23, 44, 71, 79, 184, 519, 599, 4024\}$.

2. **Explicit Jacobian $\mathbb{Q}$-Isogeny, All-Moduli Type I Level $1/3$, and Chen-Type / Plastic-Constant-$P_4$ Theorems (`Proposition 2.3`, `Theorems 1.5–1.6`, `7.4`, `Proposition 8.1`)**:
   - **Jacobian modularity (`Proposition 2.3`)**: $\mathrm{Jac}(\overline{C}_n) \sim_{\mathbb{Q}} E_1^{(n)} \times E_2^{(n)} \times E_3^{(n)}$ splits into two $\mathbb{Z}[i]$-CM elliptic curves and the quadratic twist by $n$ of the non-CM minimal elliptic curve $E_{3,\min}^{(1)} : y^2 + xy = x^3 - 9x$ of conductor $1731 = 3 \cdot 577$, proving $\mathrm{GL}_2$-automorphy of $L(s, \overline{C}_n/\mathbb{Q})$.
   - **All-moduli Type I level $n^{1/3-\varepsilon}$, Chen-type $P_2$, and radical/plastic-constant $P_4$ (`Theorems 1.5–1.6`, `Proposition 8.1`, formalized in `SieveAndLPRigidity.lean` & `PaperBlueprint.lean`)**: $p$-adic stationary phase and scaling unwinding yield level $n^{1/3-\varepsilon}$ across *all* integers coprime to $2 \cdot 3 \cdot 577$, producing $\gg \sqrt{n}/\sqrt{\log n}$ representations where $n - s(a,b)$ is either in $\Sigma_2$ or $k p q$ ($k \in \Sigma_2$, $p, q \equiv 3 \pmod 4$, $p \ge n^{1/3-\varepsilon}$), and $\gg \sqrt{n}/((\log n)(\log\log n)^3)$ representations with $\Omega(u) \le 4$ and all prime factors $\ge n^{\frac{4-3^{3/4}}{12}-\varepsilon}$ ($\frac{4-3^{3/4}}{12} = 0.14337441\ldots > \frac{1}{7}$ from $256(s-1)^4 = 27s^4$, within $1.22 \times 10^{-5}$ of the convex subgradient / two-sort LP-optimal plastic-constant root $\alpha_4^* = \frac{1}{3(\rho+1)} = 0.14338657\ldots$, $\rho^3 - \rho - 1 = 0$).

3. **Mean-Square Asymptotic, $O_\varepsilon(N^{3/5+\varepsilon})$ Exceptional Set, Positive-Density / $P_3$ / $O(M^{5/16})$-Gap Univariate Squares, Self-Dual $O_\varepsilon(N^{3/4+\varepsilon})$ 2-Ray & Single-Ray Prime Theorems, and Thin-Shell / Sparse-Additive Theorems (`Theorems 1.7, 9.8, 9.10, 9.17`, `Corollaries 1.8, 9.18`, `Propositions 9.6–9.14`)**:
   - Proves $R(n) \sim \pi\kappa\,\mathfrak{S}(n)\sqrt{n}$ in mean square with variance $O_\varepsilon(N^{11/6+\varepsilon})$, global second moment $\sum_{n \le N} R(n)^2 = \frac{847}{1530}\pi^2\kappa^2\mathcal{C}_{\mathrm{odd}} N^2 + O_\varepsilon(N^{23/12+\varepsilon})$, and via projective K3 Radon correlation bounds and an $A_2$-fold resultant for $3$-full moduli proves $R^+(n) \gg \sqrt{n}/\log\log n$ ($16 \nmid n$) outside $O_\varepsilon(N^{3/5+\varepsilon})$ exceptions.
   - **Positive lower density, squarefree $P_3$-squares & $P_2$-squares, $O(M^{5/16})$ short gaps, and exact $\mathrm{O}_7$/$\mathrm{SO}_6$ geometric monodromy for univariate squares (`Theorems 9.8, 9.10, 9.11, 9.15`, `Propositions 9.9, 9.13, 9.14`)**: Proves unconditionally $\#\{1 \le m \le M : R^+(m^2) > 0\} \ge c_{\mathrm{sq}} M$ (and in **every** progression $m \equiv r_0 \pmod Q$), $\gg M(\log M)^{-59/16-\eta}$ squarefree $P_3$-squares ($\Omega(q) \le 3$, $p \mid q \Rightarrow p \ge M^{1/4-\varepsilon}$, $R^+(q^2) > 0$), **$\gg_{a_1,t_1} M^{1/2}/\log M$ squarefree $P_2$-squares ($\Omega(q) \le 2$, $R^+(q^2) > 0$) across $\gg M^{1/4}/\sqrt{\log M}$ pairwise disjoint zero-fixed-divisor quadratic branches $g_{a_1,t_1}(u) = 2u^2 + 2u + c_0(a_1,t_1)$**, uniform **$O(M^{5/16})$ short-interval square gaps**, an elementary Hölder–Landreau single-shift bound $\gg M(\log M)^{-7/4}$, and **exact $G_{\mathrm{geom}}(\mathcal{H}_{\mathbf{k},r}) = \mathrm{O}_7(\overline{\mathbb{Q}}_\ell)$ and boundary $\mathrm{SO}_6(\overline{\mathbb{Q}}_\ell)$ geometric monodromy** (with sharp $G_2$-specialization polynomial $F_{G_2}(k_1,k_2)$ and $1$-D $r$-Fourier $\mathrm{O}_7 \leftrightarrow \mathrm{Sp}_{12}$ duality).
   - **Self-dual $O_\varepsilon(N^{3/4+\varepsilon})$ minimal 2-ray, single-ray prime, bounded $x \in \{1, 4\}$, and continuous ultra-small-$x$ compression breaking $3/4$ (`Propositions 9.18, 9.24`, `Theorems 9.21, 9.25, 9.27`, `Corollaries 9.22, 9.28`)**: Compresses both the minimal strictly positive 2-ray $\mathcal{C}_2^+ = \{2, 5\}$ and **bounded first squares $x \in \{1, 4\}$** ($x \in \{4^{v_{16}(n)}, 4^{v_{16}(n)+1}\}$ across all $n \le N$) to **$O_\varepsilon(N^{3/4+\varepsilon})$** exceptions (with two-sided lower bounds $\gg \sqrt{N}/\log N$ from prime Hasse failures $n_p = p^2 + 16$, $p \equiv 15 \pmod{128}$, and exact $2$-adic local tower $\mathcal{L}_{x=1} = \mathbb{Z}_{>0} \setminus \{1 + 4^k(8\ell+7)\}$); proves that the **single** ray $c = 2$ represents almost all odd integers, almost all primes, Chen primes, and Rivat–Wu Piatetski-Shapiro primes ($1 < \gamma < 243/205$); and proves **continuous anisotropic ultra-small-$x$ compression ($1 \le x \le n^{2\vartheta}$) breaking $O_\varepsilon(N^{3/4+\varepsilon})$ strictly down to $O_{\vartheta,\varepsilon}(N^{\Theta(\vartheta)+\varepsilon})$ with $\Theta(\vartheta) = \min(\frac{3}{4} - \frac{\vartheta}{3}, \frac{19 - 28\vartheta}{20}) \in [\frac{3}{5}, \frac{3}{4})$ for every $\vartheta \in (0, \frac{1}{4}]$** (unlocking Piatetski-Shapiro $\gamma \ge \frac{4}{3}$ and $p_1^2 + p_2^4$).
   - Yields strictly positive representations for almost all primes, short intervals $N^{3/5+\delta}$, progressions $q \le N^{2/5-\delta}$, Piatetski-Shapiro integers ($1 < c < 5/3$) and primes ($1 < c < 243/205$), binary quadratic/cubic forms, $u^2 + v^k$ and shifted Sun values $s(a',b') + v^k$ ($2 \le k \le 9$), thin-shell Goldbach–Sun $N = p + x^2 + y^2 + z^2 + w^2$ with $0 < x,y,z,w < \sqrt{2}\,N^{21/80}$ (or $\sqrt{2}\,N^{101/464}$ with $\Omega(q) \le 2$, beating the $\frac{1}{\sqrt{2}}(N-1)^{1/4}$ positive $5$-square barrier), and Waring–Goldbach–Sun representations across all degrees $k \ge 1$.

4. **Critical-Level Reductions, Exact Well-Factorable $P_3$ Thresholds, Unconditional $n$-Averaged `PK3` up to Level $1/2$, Unconditional Short-Interval $P_3$ Below $N^{1/3}$, Plücker Degree-$12$ Radial Sheaf, and Exact $\mathrm{Sp}_{12}$ & Mellin Cubic-Gauss Structure (`Theorems 1.9, 10.32, 10.33, 11.1, 11.3, 11.6`, `Propositions 10.4–10.35, 11.2–11.11`)**:
   - Proves global optimality of $C_{\mathrm{res},2,\mathrm{crit}}^* = 2.0339736\ldots > 2$ (`Prop. 10.6`), simplex-to-half-sieve parity (`Lemma 10.7`), bilinear Type II jump on $[n^{1/3}, \sqrt{n}]$ (`Prop. 10.9`), level-$\rho$ curve $\sinh(\frac{1}{2})/\sqrt{\frac{1}{2}-\rho}$ (`Prop. 10.10`), composite-modulus $q$-van der Corput floor & $m$-step Fejér saturation (`Prop. 10.28`), closed-form dilogarithm well-factorable $P_3$ threshold $\theta_3^{\mathrm{WF}} = 0.34876912\ldots < \theta_3^{\mathrm{NP}} < \theta_3^{\mathrm{Rich}} < \theta_3^{\mathrm{HR}} = \frac{\log 3}{\log 21}$ with minimal smooth range $M_+ = n^{4\delta+3\varepsilon}$ (`Prop. 10.31`), **unconditional $n$-averaged Hypothesis $\mathrm{PK3}(\delta)$ and signed/sieve Type I variance up to $\theta = \frac{1}{2}-\varepsilon$** (`Theorem 10.32`), **unconditional Fourier-completed short-interval $P_3$ representations $n - s(a,b) = 2^e u$ below $N^{1/3}$** ($\beta_3^{\mathrm{Gr}} = 0.19628\ldots < \frac{1}{5}$ for $\omega(u) \le 3$, $\beta_3^{\mathrm{rat}} = \frac{17}{60}$ via $7^{22} > 2^{57}\cdot 3^3$, and $\beta_3^{\mathrm{sq}} = \frac{5}{16} = 0.3125 < \frac{1}{3}$ for strict $\Omega(u) \le 3$ with all prime factors $\ge n^{1/10}$, `Theorem 10.33`), general $2^{\omega(\ell)+\omega_1(\ell)}$ $\mu_4$-quotient saving, inside-$\mathbf{h}$ switched $q$-K3 diagonal, anisotropic Type I law $\theta(\eta_a,\eta_b)$, and Plücker degree-$12$ $\mu_4$-descended radial slice sheaf (`Props. 10.34, 10.35`), Legendre elliptic-curve cross-correlation & multiplicative Mellin cubic-Gauss factorization of $\mathrm{Kl}_{1,1,2}$ (`Theorem 11.3`, `Prop. 11.4`), exact $\mathrm{Sp}_{12}$ / $\mathrm{Sp}_{12}^m$ monodromy (`Theorem 11.6`, `Prop. 11.7`), and quaternionic Brandt–Hecke positivity (`Prop. 11.11`).

---

## Lean 4.37.1 + Mathlib4 Complete Paper Formalization Architecture

Every theorem in [`lean/`](lean/) and [`FormalProofs.lean`](FormalProofs.lean) is machine-checked with **0 `sorry`s**, **0 custom axioms**, **0 `native_decide`**, and **0 warnings** (see [`lean/README.md`](lean/README.md) for the complete section-by-section coverage table and `[A]` unconditional vs. `[B]` explicit-`Prop` blueprint distinction):

| File / Module | Lines | Theorems / Lemmas | Formalized Mathematical Content |
| :--- | ---: | ---: | :--- |
| [`main.tex`](main.tex) | 8,136 | 132 labeled items | Complete `amsart` LaTeX manuscript (Sections 1–12 & 69-item bibliography) |
| [`lean/Sun24Conjecture.lean`](lean/Sun24Conjecture.lean) | 17 | — | Root library import aggregating all 15 formalization and audit modules |
| [`lean/Sun24Conjecture/BasicAndScaling.lean`](lean/Sun24Conjecture/BasicAndScaling.lean) | 719 | 37 | Quartic norm form $Q(a,b)$ over `GaussianInt` ($N(1+24i)=577$ prime), admissible bijections, two-way $16$-scaling (`Lemma 2.1`), $16 \mid s(a,b)$, $t^4$-scaling, and quaternionic reformulation (`Prop. 3.9(iv)`) |
| [`lean/Sun24Conjecture/LegendreThreeSquares.lean`](lean/Sun24Conjecture/LegendreThreeSquares.lean) | 812 | 22 | Complete unconditional proof of **Legendre's Three-Square Theorem** (`isSumThreeSquares_iff_not_obstruction`) via Dirichlet's primes in AP, Jacobi reciprocity, 3D box pigeonhole, and Davenport–Cassels descent |
| [`lean/Sun24Conjecture/FiveSquaresAndTwin.lean`](lean/Sun24Conjecture/FiveSquaresAndTwin.lean) | 1,563 | 47 | $\mathbb{Z}_p$ local solvability (`Theorem 3.1`), minimal 2-ray local solvability (`Prop. 9.14(i)`), infinite untwisted-twin Hasse failures (`Prop. 3.9(iii)`), and **zero-hypothesis unconditional proofs** of `Theorems 3.3–3.4` (`17` exceptions in $\mathcal{E}_5^+$) |
| [`lean/Sun24Conjecture/Why24AndJacobian.lean`](lean/Sun24Conjecture/Why24AndJacobian.lean) | 537 | 29 | Generalized shift thresholds (`Theorem 3.7`), Weierstrass cubic models & all three degree-$4$ morphisms onto $E_1^{(n)}, E_2^{(n)}, E_3^{(n)}$, minimal conductor-$1731$ curve, and $j = 433^3/46737 \notin \mathbb{Z}$ (`Prop. 2.3`) |
| [`lean/Sun24Conjecture/Why24Complete.lean`](lean/Sun24Conjecture/Why24Complete.lean) | 1,584 | 49 | Polynomial degree rigidity (`Prop. 3.6`), exact candidate sets $V(7),\dots,V(184)$, **unconditional Fermat infinite descent $X^4 - Y^4 \ne Z^2$** & $c = 24$ uniqueness on $T_6^*$, general real-analytic **Baker–Davenport reduction lemma**, and `Theorem 3.7` blueprint synthesis |
| [`lean/Sun24Conjecture/Why24DescentAndBD.lean`](lean/Sun24Conjecture/Why24DescentAndBD.lean) | 4,525 | 97 | **Zero-hypothesis elementary $2$-descent infinite descents** eliminating $R_1, R_2, R_3$, complete Fermat/Lagrange classification of all $6$ Pell orbits, $54$-digit rational Taylor logarithm enclosures, **kernel-certified Baker–Davenport collapse** (`2 × 10^{18} → m ≤ 22 → c ∈ {24, 120}`), and `thm_why24_from_matveev_only` |
| [`lean/Sun24Conjecture/LocalClassAndCertificates.lean`](lean/Sun24Conjecture/LocalClassAndCertificates.lean) | 1,577 | 36 | Pre-sieving local-class theorem mod $q_0 = 1\,329\,408$ (`Lemma 7.1`), kernel-verified `IsSun24Rep n` ($n \le 5000$) and `IsSun24PosRep n ↔ strip16 n ∉ E4_prim` ($55$ primitive exceptions $\le 3832$, $n \le 4000$), $10^{13}$ & $2 \times 10^{13}$ witnesses, and Wu $P_2$ thin-shell witness |
| [`lean/Sun24Conjecture/TensorAndDispersion.lean`](lean/Sun24Conjecture/TensorAndDispersion.lean) | 626 | 30 | Rational $4$-term Waring decomposition, $\det \mathrm{Cat}_2(Q) = -5192/27 \ne 0$, $3$-adic apolarity obstruction (`Prop. 3.11`), Weyl differencing & fold quartic (`Prop. 9.2`), inhomogeneous & composite K3 pencil eliminations (`Props. 10.23, 10.25`), 1D fiber $L^1$-collapse (`Prop. 10.26`), and mod-$p$ Parseval floor (`Prop. 10.27`) |
| [`lean/Sun24Conjecture/SieveAndLPRigidity.lean`](lean/Sun24Conjecture/SieveAndLPRigidity.lean) | 2,625 | 53 | Radical $P_4$ root $\alpha_4 > 1/7$, plastic-constant $\rho^3-\rho-1=0$ convex subgradient LP-optimality & $2^R$ parity symmetrization (`Prop. 8.1`), $\rho_{-s} \ge \mu_{\mathrm{sq}}*1*\chi_{-4s}$, general **Hölder–Landreau truncated divisor majorant** & $g(p) < 7/4$ (`Prop. 9.9`), divisor-factorization dichotomy (`Prop. 10.30`), $\sinh(1/2)$ maximum (`Prop. 10.10`), mod-$p$ Fourier amplifier conservation (`Prop. 10.12`), and $p$-adic Hilbert-filtration $7/32$ limit (`Prop. 10.13`) |
| [`lean/Sun24Conjecture/ConjectureBridges.lean`](lean/Sun24Conjecture/ConjectureBridges.lean) | 461 | 20 | Univariate quartic Bunyakovsky bridge above $5000 \implies \forall n \in \mathbb{N},\; R(n) > 0$, well-factorable parity closure (`Theorem 10.18`), Hooley $R^*$ & Greaves $P_3$ threshold (`Prop. 10.21`), and LP dual-measure optimality of $\mathcal{W} \equiv 1/2$ (`Prop. 10.5`) |
| [`lean/Sun24Conjecture/HyperKloostermanAndMellin.lean`](lean/Sun24Conjecture/HyperKloostermanAndMellin.lean) | 1,981 | 36 | Zero-error Type II bilinear cofactor bijection (`Prop. 10.9(i)`), double $\mathrm{GL}_2$ Kloosterman product $\mathrm{Kl}_{1,1,2}(a,-a,\gamma;p) = K(a,\gamma;p)K(a,-\gamma;p)$ (`Prop. 11.2`), Plancherel, Legendre elliptic-curve cross-correlation, fourth moment & multiplicative Mellin cubic-Gauss factorization (`Theorem 11.3(i)–(iii)`), three-way Bézout congruence (`Prop. 9.11(i)`), and $\mu_4$-vanishing (`Prop. 10.30(i)`) |
| [`lean/Sun24Conjecture/PaperBlueprint.lean`](lean/Sun24Conjecture/PaperBlueprint.lean) | 3,310 | 86 | Complete main-theorem blueprint (`Theorems 1.3–1.9`, `Prop. 3.5`, `§6`, `Lemma 9.3` $\frac{21}{20}$ & $\frac{847}{1530}$, `Prop. 9.7(i)–(v)`, `Theorem 9.8`, `Prop. 9.13(i)`, `[propext]`-only `2,250`-class mod-$2400$ 2-ray pre-sieve `Prop. 9.14(ii)`, `Theorem 9.17` mollifier sign-bootstrap & $16^k$ transfer, pure-ZFC Chen $P_2$ & Richert $\Omega(u)\le 4$, $\sum_{d\mid u}\chi_4(d)\ne 0 \implies 2^e u\in\Sigma_2$ + Dirichlet hyperbola, unified `Theorem 1.9(i)–(iii)` bridges at $N_0 = 5000$) |
| [`lean/Sun24Conjecture/NewBreakthroughsH123.lean`](lean/Sun24Conjecture/NewBreakthroughsH123.lean) | 1,176 | 30 | `[propext]`-only `2,025`-class mod-$2400$ single-ray $c = 2$ pre-sieve, $2$-adic `{14,24,30}` impossibility & **Universal Single-Ray Dietmann–Elsholtz Hasse Failure** $ct^4+z^2+w^2 \ne cp^2$ (`Prop. 9.18(iii)`), $3/4$ saddle & Rivat–Wu $205/243$ prime unlock (`Cor. 9.22`), Del Pezzo pre-sieve, Richert squarefree $P_3$ $\Omega(q)\le 3$ & $O(M^{5/16})$ odd-stepdown identity (`Theorem 9.10`), exact polar-cubic discriminant identity $F_{\mathrm{fold}} = 577\,\mathrm{disc}(C_{\mathbf{k}})$ & almost-all-squares threshold (`Prop. 9.14`), Buchstab capping & minimal smooth range (`Prop. 10.31`), $n$-averaged `PK3` bound (`Theorem 10.32`), and switched $q$-K3 conductor laws (`Prop. 10.34`) |
| [`lean/Sun24Conjecture/NewBreakthroughsJ123.lean`](lean/Sun24Conjecture/NewBreakthroughsJ123.lean) | 1,160 | 32 | Reference-box strict positivity $30\,s(a,b) < L^4$, Halberstam–Richert $(s_0-1)^3+1 = s_0(s_0^2-3s_0+3)$, zero-axiom certificate $7^{22} > 2^{57}\cdot 3^3$ & real-log positivity (`Theorem 10.33`), anisotropic Type I level $\theta(\eta_a,\eta_b)$ & Plücker inflection identity $F_{\mathrm{fold}} = 577\,\mathrm{disc}_s$ (`Prop. 10.35`), zero-fixed-divisor $P_2$-square family & multi-branch disjointness & Lagrange–Gauss barrier (`Theorem 9.11`, `Remark 9.12`), polar-branch Heron / $F_{G_2}$ factorization (`Theorem 9.15(i)`), unbounded $2$-adic tower $\mathcal{L}_{x=1}$, zero-axiom mod-$480$/$2400$ $x \in \{1,4\}$ pre-sieve, infinite Hasse failures $1+4^k u$ and $p^2+16$, and ultra-small-$x$ curve $\Theta(\vartheta) \in [\frac{3}{5},\frac{3}{4})$ (`Prop. 9.24`, `Theorem 9.27`) |
| [`lean/Sun24Conjecture/AxiomAudit.lean`](lean/Sun24Conjecture/AxiomAudit.lean) | 1,410 | 332 `#print axioms` | Compile-time `#guard_msgs in #print axioms` audit across 332 public theorems verifying exclusive dependence on `{propext, Classical.choice, Quot.sound}` |
| [`FormalProofs.lean`](FormalProofs.lean) | 990 | 47 (+ 12 `#print axioms`) | Standalone zero-import core-Lean (`v4.37.1`, `Init` only) verification of norm-form identities, two-way $16$-scaling, infinite untwisted-twin Hasse failures, "Why 24?" thresholds, $10^{13}$ & $2 \times 10^{13}$ witnesses, the $N^{1/4}$ positive $5$-square barrier, Plücker inflection/$A_2$-fold identity, $7^{22} > 2^{57}\cdot 3^3$, and reference-box strict positivity |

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

### 3. Complete 41-Program Ancillary C Verification Suite (`code/`)

See [`code/README.md`](code/README.md) for the theorem-by-theorem index of all **41** standalone C programs (`gcc -O2 -Wall -Wextra -Werror -lm`):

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
