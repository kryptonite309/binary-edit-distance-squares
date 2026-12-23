# Rebuilding the research manuscript

The editable article starts in [paper/main.tex](paper/main.tex). The equations and the figure are native LaTeX and TikZ. The width-seven exposition in `square.tex`, `mass.tex` and `structure.tex` comes from the [public working paper](https://github.com/kryptonite309/binary-edit-distance-squares/tree/a9fa94ce55ac85e8afd9989c2aadbc6ce96d9557/paper). The new material is in `columns.tex`, `pricing.tex`, `verification.tex`, `numbers.tex` and `certificate.tex`. The final parameters in `instance.tex` must agree with the separate computational supplement.

## Building on Linux

Use Python 3.11+, Bash, coreutils, GNU sed, pdfLaTeX and BibTeX. The tested environment used TeX Live 2026 with the standard mathematics, graphics, fonts and journal packages. Use the [CPC author instructions](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/information/author-instructions/preparing-your-materials) to obtain the [publisher's class archive](https://www.cambridge.org/core/services/aop-file-manager/file/5eb95eb34c50b72af111ee82/CPC-cls-May-2020.zip). The archive and modified publisher files are excluded from this source bundle. The expected archive SHA-256 is `3c23eb8713e1c8faac9c7030e97ffda05d85bcabdaf151a094a59ddc2703e328`.

~~~bash
sha256sum -c SHA256SUMS
python3 -IB prepare_class.py /absolute/path/to/CPC-cls-May-2020.zip
bash build.sh manuscript
~~~

The first command checks this edition before editing. The second reads the local archive without a network request. The third writes `manuscript.pdf` and keeps the build logs in `audit/`. Set `CPC_SCRATCH` to an existing working directory if needed. The script prints the path of the new scratch subdirectory. The output preserves live text, mathematical fonts, bookmarks and links. Byte-level identity depends on the TeX installation.

## Review layout

The CPC class dates from 2020. In a disposable working copy only, the script normalizes line endings, removes the obsolete input-stack override, omits two unused package imports and disables the online driver. The article restores the current document and output routines, uses A4, adapts run-in headings and suppresses production metadata. The original class and bibliography style are hash-checked. This layout is for review. Editorial production may require a different current class or different source packaging.

The source does not include the computational data or logs from the author's workstation. The companion archive is `Xu-supplement-rad7m.zip`. Consult its README for the verification commands.

The separate Lean replay for Theorem 1.1 is in `Xu-Lean-rad7m.zip`. Its complete instance uses 116 native decisions. The journal class and style files have not been redistributed.
