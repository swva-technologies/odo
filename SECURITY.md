# Security policy

Odo isolates guests from each other and from the host.  A flaw in that
isolation is a vulnerability.

## Reporting

Please report suspected vulnerabilities privately through GitHub's
[security advisories](https://github.com/swva-technologies/odo/security/advisories/new)
for this repository, not in a public issue.  Include:

- a summary and the affected paths and lines;
- a severity estimate (Critical / High / Medium / Low) and how it is reached
  (from a guest, from another component, from the build);
- a reproduction or evidence;
- a suggested fix, if you have one.

Vulnerabilities in the seLe4n kernel itself belong to
[seLe4n](https://github.com/swva-technologies/seLe4n); report those there.

## Scope

In scope: guest-to-VMM and guest-to-guest escapes, information leaks across
VMs, denial of service against the monitor from a guest, gaps between the
Lean specification and the running code that create false assurance, and build
or CI weaknesses (unpinned inputs, injection, unsafe permissions).

The trust assumptions are stated in [`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md).
