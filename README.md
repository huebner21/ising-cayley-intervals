# Prescribing the Ising critical coupling on Cayley graphs

K. Hübner · [ORCID](https://orcid.org/0009-0001-6425-9527)

[Manuscript](Paper/main.pdf) · [LaTeX source](Paper/main.tex) · [Lean assumptions and replay](Lean/README.md) · [Finite controls](Checks)

Theorem 1 constructs intervals of magnetic critical couplings for a homogeneous ferromagnetic Ising model on infinite Cayley graphs. The degree-six example has a rational critical coupling even though its neighbourhoods agree with those of the regular tree through radius 603. The tree has a transcendental critical coupling. The proof uses bounds on the effect of closing a long walk on the susceptibility.

- Sections 2–4 give the magnetic criterion and the explicit rational example.
- Section 5 treats the remaining degrees. Proposition 2 in §5.3 gives an interval of susceptibilities at fixed temperature, quantifies the overlap of the two intervals at each decision, and specifies how much local geometry those decisions preserve.
- Section 6 addresses the least possible degree at small couplings. Section 7 proves Corollary 3 on algebraic independence and explains the obstruction to imposing cubic neighbourhoods everywhere.
- Appendix A gives the alternative covering proof that is partially checked by the Lean companion.

## Verification scope

The Lean companion checks selected implications under explicit hypotheses. It includes the conditional proof at the exact rational target, selected covering and magnetic arguments and numerical inequalities. The construction and interpretation of the infinite spin systems, the general switching argument, Proposition 2 and Corollary 3 require the written proof.

## Reproduction

Run pdfLaTeX three times on `main.tex` in Paper with the newpx fonts installed. The [Lean guide](Lean/README.md) specifies versions and assumptions. For the finite tests use Python 3.10 or later with assertions enabled in Checks.

~~~sh
python3 verify.py
python3 finite.py
python3 crosscheck.py
python3 girth.py
~~~

The first script regenerates [the exact rational number](Checks/rational.txt). The other scripts check finite examples. They do not prove the infinite-volume theorems. See [licensing](LICENSE.md) and [credits](NOTICE.md).
