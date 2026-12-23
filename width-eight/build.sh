#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
[[ $# -eq 0 || ($# -eq 1 && $1 = manuscript) ]] || exit 2
p="$PWD"
base=${CPC_SCRATCH:-${TMPDIR:-/tmp}}
mkdir -p "$base"
job=$(mktemp -d "$(realpath "$base")/tex.XXXXXXXX")
export TEXMFVAR="$job/var" TEXMFCONFIG="$job/config" TEXMFHOME="$job/home" TMPDIR="$job/tmp"
export LC_ALL=C TZ=UTC SOURCE_DATE_EPOCH=1797897600 FORCE_SOURCE_DATE=1
mkdir -p "$TEXMFVAR" "$TEXMFCONFIG" "$TEXMFHOME" "$TMPDIR"
cp audit/CPC_Macro/{cpc.cls,cpclike.bst} "$job/"
cp paper/*.{tex,bib} "$job/"
cd "$job"
echo "$job"
echo 'f953a7b5196179ead6ae49a8723299ebf86e8556b60529d50130524e88d47f8e  cpc.cls' | sha256sum -c -
echo '59e9883c41f8d1cec0930f7e5b7697ffb018dd78c1137c09081796246f494b83  cpclike.bst' | sha256sum -c -
for k in cpc.cls cpclike.bst; do tr '\r' '\n' <"$k" > normalized; mv normalized "$k";done
# Apply legacy compatibility fixes to this throwaway copy only.
sed -i '791,798d;s/\\ExecuteOptions{online,final}/\\ExecuteOptions{final}/; /\\usepackage{arydshln}/d; /\\setlength\\dashline/d; /\\usepackage{proof}/d' cpc.cls
pass(){
    pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape main.tex >run.log || { tail -23 run.log;exit 2; }
}
pass
bibtex main
pass
pass
pass
grep -E 'Warning|full|Output written|Missing character' main.log | tail -18 || true
if grep -Eq 'Overfull|undefined references|undefined citations|multiply defined|Missing character|Citation .+ undefined|Reference .+ undefined' main.log; then exit 4; fi
if grep -q '^Warning' main.blg; then exit 5; fi
cp main.pdf "$p/manuscript.pdf"
cp main.log "$p/audit/manuscript.log"
cp main.bbl main.blg "$p/audit/"
sha256sum main.pdf
