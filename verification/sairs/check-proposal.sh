#!/usr/bin/env bash
# Run from a fresh, pinned checkout of the Left to Solve Biology repository.
set -eu
pkg=$(cd "$(dirname "$0")" && pwd)
id=sairs-global-stability-conjecture
case "${1:-}" in
  989)
    owner=bigdog69-lab
    commit=98695446a83fcab938f7ad44e3b3d8e2ad071d38
    digest=d573765b6584e1753ba1d8dd524edbbc6eef751cb63b5dab53d42b33239c185e
    ;;
  1133)
    owner=0thomas
    commit=5699695aa316ad98d177f0def69e4b07cf7e3a9f
    digest=aac9028e44e1588eafde44d04e391f05eb8212fec3a055019eb44fba61cf8535
    ;;
  *) echo "Usage: bash check-proposal.sh 989|1133 [local-statement-file]" >&2; exit 2 ;;
esac
s="Statements/$id.lean"
p="proofs/$id.lean"
if [ -e "$s" ] || [ -L "$s" ] || [ -e "$p" ] || [ -L "$p" ]; then
  echo "Use a fresh checkout with neither target file present." >&2
  exit 2
fi
(cd "$pkg" && sha256sum -c SHA256SUMS)
echo "398f1b8cabbe94e3b27a992ac33f0bed991af4dcfa1a197569f19c9b537afe22  tools/guard.py" | sha256sum -c -
echo "4d5405557364a67ff44dc7bf9a0595328e0225ecdc52f02ec314156014ef5063  problems/$id.json" | sha256sum -c -
mkdir -p Statements proofs .lake/build/lib/lean/Statements
if [ -n "${2:-}" ]; then
  cp "$2" "$s"
else
  git fetch --no-tags "https://github.com/$owner/left-to-solve-biology.git" "$commit"
  git show "$commit:$s" > "$s"
fi
echo "$digest  $s" | sha256sum -c -
cp "$pkg/pr$1/$p" "$p"
python3 -I tools/guard.py "$s"
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o ".lake/build/lib/lean/Statements/$id.olean" "$s"
python3 -I tools/guard.py "$p"
