## Summary

<!-- What changed and why. Name the workstream (e.g. WS-VM VM2). -->

## Checklist

- [ ] One coherent slice of one workstream
- [ ] Transitions explicit and deterministic; no panics on guest data
- [ ] Proofs updated with the code (spec / core / refinement)
- [ ] No third-party dependency added
- [ ] `./scripts/test_smoke.sh` passes; `./scripts/test_full.sh` if `rust/` or a proof changed
- [ ] Docs synchronized (README, spec, claims, threat model, debt register)
- [ ] Patch version bumped (`scripts/version_sync.py bump`) and its changelog entry file written (at most ten lines)
