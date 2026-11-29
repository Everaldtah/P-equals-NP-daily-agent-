#!/bin/bash
# Build CaDiCaL (needed for LRAT proofs: notes/data/lrat-link/mkrow.py in the fork calls `cadical`).
# About 1.5 min on the runner. Then: export PATH=/tmp/cad/src/build:$PATH
set -e
mkdir -p /tmp/cad && cd /tmp/cad
[ -d src ] || git clone -q --depth 1 https://github.com/arminbiere/cadical src
cd src && [ -x build/cadical ] || { ./configure >/dev/null && make -j4 >/dev/null; }
ls -la /tmp/cad/src/build/cadical
