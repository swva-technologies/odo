# Claim / evidence index

Each public claim Odo makes, and the artefact that checks it.  A claim with
no mechanical evidence is listed with its review status instead.  Every
theorem cited here is restated in `tests/TheoremSurface.lean`, whose build
fails if one is renamed, removed or weakened.

| Claim | Evidence |
|---|---|
| No Lean proof uses `sorry`, a declared axiom or `native_decide` | `tests/AxiomAudit.lean` (Lean `collectAxioms`; runs in Tier 1); `warningAsError` in `lakefile.toml` |
| Specifications and their proofs do not depend on the kernel; only `Odo.System` does | `tests/ModuleAudit.lean`, over the import graph in the compiled modules (Tier 1, pre-commit) |
| No `Odo` module escapes the audits | same audit: every file under `Odo/` must be one it loaded |
| Each gate fails when what it checks is broken | `scripts/test_gates.py` (Tier 2): one or more planted violations per gate, each with its expected diagnostic |
| No third-party code in Rust or Lean | `scripts/check_dependency_policy.py` over `cargo metadata --locked` and `lake-manifest.json` (Tier 0, pre-commit) |
| A Rust crate that uses seLe4n uses the commit Lean does | same script: one seLe4n commit across Cargo and Lake; `odo-rt` is the first Rust crate that uses it |
| `unsafe` only in a core's linked declaration, the bare-metal test program, and the runtime's entry and shared-memory modules | `scripts/check_unsafe_census.py`, from what the compiler reports with its lint forced on (Tier 1); code that another crate's macro expands to is not reported, and only `odo-rt` exports one; clippy `-D warnings` (Tier 1, Tier 3) |
| Memory another domain can write is accessed in one module, one volatile word at a time, and what is read is untrusted | `odo_rt::shared`; same census, over the volatile functions named in `rust/clippy.toml` |
| A capability slot is handed out once, and only for its table's kind of object | `odo_rt::slots` and its tests; the planted violations in `scripts/test_gates.py` do not compile |
| A component that returns or panics stops at a breakpoint that names which, and one that overruns its stack faults below its image | `scripts/check_component_stops.py` under QEMU's user emulator (Tier 3); on seLe4n itself this waits for X2 |
| The guest memory map's specification keeps regions pairwise disjoint | `Odo.Spec.GuestMem.insert_preserves_disjoint` |
| In that specification a guest address lies in at most one region | `Odo.Spec.GuestMem.Disjoint.address_unique` |
| The syndrome decoder that runs meets its specification on every input | `Odo.Refinement.Decode.decode_eq_spec`; the linked code replays 4,672 of the specification's vectors on the host (Tier 2) and on the bare-metal target (Tier 3) |
| The specification reads the syndrome as the Arm manual defines it | review on 2026-12-24: every field against a published copy of Arm's `ESR_EL2` description, and the positions and status codes against the decoders in Linux (`esr.h`) and Fuchsia (`arm-esr.py`); no mechanical evidence |
| A proved core allocates nothing and depends on nothing it is linked with | `rust/core-build/link.rs`, which every core's build script runs, links the core alone and fails on an undefined symbol or writable data |
| Every segment of a program file Odo accepts is inside the file and the user address space, is not both writable and executable, and shares no page with another | `Odo.Spec.Elf.scan_sound`, `scan_pages_disjoint`; `Odo.Refinement.Elf.segments_eq_spec`, `scan_eq_spec`; the linked code replays 33,595 vectors on the host (Tier 2) and the target (Tier 3).  The Rust loop that feeds the core is held to the proved one by review and tests |
| The items of an accepted boot bundle are inside it and share no byte with each other or the table; a truncated bundle is refused | `Odo.Spec.Bundle.scan_sound`, `items?_truncated`; `Odo.Refinement.Bundle.items_eq_spec`, `scan_eq_spec`; 17,982 vectors, replayed likewise; the same note on the loop |
| A message between Odo's programs arrives as it was sent, and a frame that is not exactly one the specification writes is refused | `Odo.Spec.Message.message_roundTrip`, `decode_canonical`; `Odo.System.delivered_frame`, over seLe4n's own definitions; `Odo.Refinement.Message.kind_eq_spec`, `pack_eq_spec`, `detail_eq_spec`; 66,730 vectors, replayed likewise.  That the Rust face puts each field in its word is by review and tests |
| The manifest validator accepts exactly the well-formed manifests, and names the first reason to refuse any other, on every sequence of words | `Odo.Refinement.Manifest.validate_eq_spec`, `validate_iff_wellFormed`; `Odo.Spec.Manifest.check_iff`.  That the Rust loops are the ones proved is by review and by replay: 39,775 rows and 4,205 whole manifests, on the host (Tier 2) and the target (Tier 3) |
| In a well-formed manifest an address has one owner, a program is given nothing that carries information where no flow is declared, and each core's budgets fit it | `Odo.Spec.Manifest.Manifest.WellFormed.region_unique`, `undeclared`, `core_admitted`.  That the kernel's state matches the policy is VM11.5 |
| The manifest's flows, budget costs, cores and priorities are seLe4n's own, and its labels keep at most two domains apart | `Odo.System.flowsTo_eq_kernel`, `share_eq_kernel`, `placed_iff_kernel`, `no_three_apart` |
| The SHA-256 core computes the hash FIPS 180-4 defines, for every message of whole bytes shorter than 2^61 bytes | `Odo.Refinement.Sha256.sha256_eq_spec`; the specification against `constants_eq_cubeRoots`, `initial_eq_squareRoots` and NIST's examples in `tests/WholeSha256Vectors.lean`.  That the Rust loops are the ones proved is by review and by replay: 10,808 steps and 257 whole messages, on the host (Tier 2) and the target (Tier 3), and NIST's message of a million letters on the host |
| Every reason to refuse a manifest has a manifest refused for it | `tests/WholeManifestVectors.lean`, checked when it is built |
| A server never takes a signal for a call, or a call for a signal, if its badges were minted by `Client::badge` and `Signals::badge` | `odo_rt::events` and its tests, against a stand-in for the kernel; on seLe4n itself this waits for X2 |
| A component has no text formatting code, and a trace line holds only digits, spaces and its line end | `scripts/check_component_formatting.py`, over the example components' symbol tables (Tier 3); `odo_core_message::trace_line` and `odo_rt::trace`'s test |
| What Odo's linker script and bundle tool write, those readers accept | `rust/odo-core-bundle/tests/built_components.rs` (Tier 3) |
| No Odo library or program refers to Rust's allocator | `scripts/check_no_allocation.py`, over the target build's symbol tables (Tier 3); a generic function that nothing instantiates is not seen |
| Shell code cannot decide from a value a guest chose | `odo_untrusted::Untrusted` has no operation; `scripts/check_dependency_policy.py` limits who can open one; the planted violations in `scripts/test_gates.py` do not compile |
| A call to the linked decoder costs at most 16 instructions more than the same decoder in Rust | `odo-core-image` under QEMU's exact instruction counting (Tier 3); 44.0 against 34.8 at v0.1.3 |
| Every exception class a guest can raise has one exit kind, and the rest are `unknown` | `Odo.Spec.Exit.Kind.ofClass_eq_iff`, `ofClass_unknown_iff` (all 64 classes) |
| The core that runs names every exit, who answers it and how far to move the program counter as the specification does | `Odo.Refinement.Exit.exit_eq_spec`; 1,024 vectors, on the host (Tier 2) and the target (Tier 3) |
| A debug exception is an exit only for a VM that is debugged from outside, and being debugged changes no other exit | `Odo.Spec.Exit.kindOf_eq_debug_iff`, `kindOf_eq_iff`.  That the hardware raises none otherwise rests on the kernel's trap configuration (X12) |
| In the specification an accepted guest access or buffer lies wholly in one region that allows it, and no sum wraps | `Odo.Spec.MemoryMap.resolve_in_bounds`, `resolveRam_in_bounds`; `add_wellFormed` keeps their premise |
| The linked core refuses a region that overlaps, and accepts a guest's access or buffer exactly when the specification does, after at most 16 probes of a sorted table | `Odo.Refinement.MemoryMap.append_eq_spec`, `find_eq`, `access_eq_spec`, `buffer_eq_spec`, `access_in_bounds`, `buffer_in_bounds`; `Odo.Spec.MemoryMap.append_ordered` keeps their premise.  That the Rust loop is the one proved is by review and by replay: 14,645 vectors and 5,813 lines of whole maps, on the host (Tier 2) and the target (Tier 3) |
| Code that asks for a resolved place or buffer cannot be given another | `odo_core_memory_map::Place` and `Buffer` have private fields and one constructor each |
| A timer's computed deadline is the first tick its interrupt line is up | `Odo.Spec.Timer.delay_correct`, `delay_none` |
| `CPU_ON` starts only a processor that is off, at an entry point in RAM, and a power call changes no other processor | `Odo.Spec.Power.cpuOn_starts_iff`, `step_frame` |
| In the specification a reserved distributor access does nothing, and no guest write breaks the distributor's state or changes another processor's private interrupts except by sending an SGI | `Odo.Spec.Distributor.read_reserved`, `write_reserved`, `write_wellFormed`, `writeRegister_private` |
| The interrupt offered next is the most urgent enabled, pending one, none is forgotten, and a shared one goes to one processor | `Odo.Spec.Delivery.selected_is_highest_pending_enabled`, `select_none`, `shared_goes_to_one` |
| A trapped system register has one answer, and each listed hidden feature reads as absent on any hardware | `Odo.Spec.SystemRegister.rule_unique`, `hidden_absent` |
| A virtio driver cannot take a device's status out of order, and a device hears only of an enabled queue while it runs | `Odo.Spec.VirtioTransport.writeStatus_in_order`, `write_wellFormed`, `notify_only_live` |
| An accepted descriptor chain is in RAM, acyclic and no longer than its queue, even if the guest rewrites memory between any two reads | `Odo.Spec.Virtqueue.walk_sound` (for every answer to every read) |
| An allowed block transfer stays inside the device, and a socket packet carries its sender's address | `Odo.Spec.VirtioDevice.transfer_in_capacity`, `parseSocket_sound` |
| The guest architecture specifications read the architecture as Arm and OASIS define it | `tests/ArchitectureExamples.lean`; review on 2026-12-24 against Linux v6.12's `esr.h`, `psci.h`, `arm-smccc.h`, `arm-gic.h`, `sysreg` table and virtio headers, its KVM handlers, and a published copy of Arm's timer register text; the GIC, PSCI, SMCCC and virtio documents themselves were not read |
| A thread backs at most one vCPU | `Odo.System.VmAuthority.vcpuThread?_injective` (given `WellFormed`) |
| Error codes are stable across languages | `Odo.OdoError.code` / `code_injective`; `odo_types::OdoError::code`, compared with every name and code Lean prints (`tests/WholeMemoryMapVectors.lean`, Tier 2) |
| No FP/SIMD in Odo's code | `aarch64-unknown-none-softfloat` target (Tier 3) |
| Overflow is never silent in release | `overflow-checks = true` in `[profile.release]` |
