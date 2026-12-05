#!/bin/sh
# Builds the reproduction, the rules, the learned rules and every emitted
# certificate against software-is-composable at the PR #9 pin; writes CHECK.log.
set -eu
cd "$(dirname "$0")"
cp results/Certificates.lean Composition/Certificates.lean
cp results/Learned.lean Composition/Learned.lean
lake build 2>&1 | grep -v "^⣿" | grep -E "Composition/|error|Build completed|warning" > CHECK.log || true
grep -q "Build completed successfully" CHECK.log
! grep -q "sorryAx" CHECK.log
