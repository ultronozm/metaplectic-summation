#!/bin/bash
# tex-site `final` hook: fail on unresolved references in the LaTeX logs
# of this build, and on "??" in the HTML.
set -o pipefail
status=0
logs=$(ls -- *.log 2>/dev/null)
if [ -n "$logs" ] && found=$(grep -E -H "(Reference|Citation) .* undefined|There were undefined|Label\(s\) may have changed|Rerun to get cross-references" $logs); then
    echo "Unresolved references:" >&2; echo "$found" >&2; status=1
fi
if found=$(grep -l '??' -- *.html); then
    echo "?? in HTML: $found" >&2; status=1
fi
exit $status
