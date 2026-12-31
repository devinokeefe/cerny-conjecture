# Manuscript

[Read the PDF](subcubic-reset-thresholds.pdf) · [Main LaTeX file](latex/main.tex) · [Formal proof guide](../PROOF_GUIDE.md)

## Build

Use a recent TeX Live or MiKTeX installation with the packages listed in
[layout.tex](latex/layout.tex) and the AMS article class. From the
repository root, run

```sh
cd manuscript/latex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The result is `manuscript/latex/main.pdf`. Run again if the log asks for
another pass. The bibliography is part of the LaTeX source. No external
figures, bibliography processor or shell commands are required.

## Reading order

* §§1–3 state the theorem, choose a sequence of strict records and
  describe the limiting minimum ranks.
* §§4–8 prove Theorem 8.1. A large word image cannot simultaneously
  lose very few points and admit too few distinct return maps.
* §9 treats a constant rank profile. §§10–11 treat the first
  interval of a profile with an interior drop. §12 combines them.

The [proof guide](../PROOF_GUIDE.md) describes where these arguments
enter the Lean proof and where its order differs from the manuscript.
