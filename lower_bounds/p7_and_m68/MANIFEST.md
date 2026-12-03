# Proof Artifacts & SHA-256 Manifest (2026-11-28)

Self-contained reproducible sources and certificates (zero hardcoded local paths) for:
- `F2:P6 = 17` (pure Lean-4 kernel proof, `lean/p4_p5_p6_kernel/`, 518 exact Nat Farkas leaves across 15 S_3-orbits)
- `F2:P7 >= 20` (5D subspace `W_0^perp`, two independent C enumerators `enum_p7_v0perp_asc.c` and `enum_p7_v0perp_desc.c`, 915 raw multisets, doubly refuted by `vs3.cc` and `cs2m32.c`, plus 3 verified rank-20 barrier schemes)
- `F2:M6_8 >= 16` (32 hyperplanes, 125,440 raw s=13 cases and 108,070,912 raw s=14 cases, two independent enumerators and solvers)
- `O1` commutative GL_2(F_2) flip-graph benchmarks and extra verified schemes `T12`, `T13`, `T14`

| file | sha256 |
|-|-|
| `vs3.cc` | `aef6961018ac6483081515ee767c843fcfc6eb4b2c11294459f711a5a6eab5b9` |
| `enum_p7_v0perp_asc.c` | `f3aff907c0582ec5aa7806ff03e5638b2c7a8ee287e6abd48cd35afba38550c7` |
| `enum_p7_v0perp_desc.c` | `6e10c62f9dce9dba5b388e266ff2ca330e1f24f9b59603e54a0838535ba8fc07` |
| `prove_M68_ge16.py` | `173cfe3dc96235a5a4697f5e7d9894adee880b605fdf66990f8b78cdf0adfd00` |
| `enum_m6_32c.c` | `7e90470a8d48df755482384bb7b711eb51223ec2a593768c02ff34f6d2c01ab1` |
| `enum_m6_indep.c` | `04ab269bc1169c97cce878e5275ce71a1334a0b46a643e236921c1c72e7627a3` |
| `engpass_solver.c` | `815b0529d87e381cd782b43c2aa5a698e7eb549153d761ec1f298e1e820c67cf` |
| `cs2m32.c` | `cdc259454cfb382b09d7e44c61581effd5d486a605ed00ca7a035c3b2163cc0f` |
| `verify_p7_ge20_python.py` | `3ac59285609771e3eee1a030f40c1e7665777f325f3b44189c25c9d53523136e` |
| `v0perp_s19_all915_raw.txt` | `63ee9449d2cd0c7be4204218b2cb1defc72ae57847572ccb2a26a044794a489a` |
| `v0perp_s20_sat_schemes.json` | `07515657894ae1ac254f28066cf65115bff65f2298ad198e894a64a4bcdd4ab2` |
| `V0perp_5x7x13.tens` | `1d245a58e078350511f759eb34d75f0d6f68f0c2c2703f5182785d682647e45a` |
| `p6_export_farkas.c` | `d5460a65760f282ab1c178201fd99e2fe3b18bb999f18f31b6c092b77147d074` |
| `build_p6_lean.py` | `155a652baeac67e4215ab19c9fae5ec7f7a1c02cbcb5bc01cbac67e0967bf798` |
| `p6_farkas_cert.json` | `66180bfe3d1196651dc0e8370462d92ce4152a5d693c5e16af8efd3535b4db1d` |
| `flip_comm.c` | `77369f9efaea1f0172e01ab50cded14bdc1baf57abafa57bb89ae331e2ddb8f7` |
| `run_track4_o1.py` | `732c2d162fae4228d0c2a52cca1befceea6682343f083d81dbad282f2dbe8cfe` |
| `track4_o1_results.json` | `91631397c3bcb68e39da59cef127e6be14a1e14cde1e91c39fff323145800d63` |
| `make_github_graphics.py` | `1606f18d7b319a4b8cc9a03ac6aa83aad25b9ea3746f98e1d8b759400e4a3393` |
| `m68_s13_all.txt` *(regenerable via `enum_m6_32c` & `enum_m6_indep`, not stored; single-threaded/canonical order)* | `ec37c0c56de469e65b330787f073574ebae6df17c4d3830f0e25f86739fd8acb` |
| `m68_s14_all.txt` *(regenerable via `enum_m6_32c` & `enum_m6_indep`, not stored; single-threaded/canonical order)* | `e4d974aadbc4c22714e03acf18292cc960b7e31d8552930484cc36634ef59ec3` |
