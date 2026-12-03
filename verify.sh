#!/bin/sh
# Run from this result or by absolute path. See README for first-time setup.
set -eu
cd "$(dirname "$0")"
exec python3 verify.py "$@"
