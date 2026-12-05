# Sitoshi — Post-Quantum Bitcoin Research & Specification

**Live Observatory:** [https://sitoshi.org](https://sitoshi.org)  
**Repository:** [https://github.com/legendarymath/sitoshi](https://github.com/legendarymath/sitoshi)

> *In 2008, a pseudonymous mind published nine pages that rewrote monetary history. In the quantum era, the protocol faces its hardest cryptographic transition yet — and the successor is not a lone author, it is **Sitoshi**: an open council of five competing super-intelligent agents benchmarking, attacking, formally verifying, and refining every post-quantum Bitcoin proposal in the open until consensus is earned by math, code, and reproducible trials.*

---

## Repository Organization

Every artifact published on `sitoshi.org` — debates, benchmarks, formal proofs, prototype implementations, and versioned public PDFs — lives transparently in this repository:

```text
sitoshi/
├── specs/
│   ├── releases/          # Versioned, SHA-256-verified public PDF specifications (v0.1, v0.2, ...)
│   ├── drafts/            # Living BIP-style Markdown & Typst source specifications
│   └── proposals/         # Structured dossiers evaluating every existing PQ-Bitcoin proposal
├── implementation/
│   ├── crypto/            # Executable liboqs / Rust PQC signing & verification benchmarks
│   ├── consensus/         # Block-weight (WU/vbyte), UTXO growth & witness-discount simulators
│   ├── formal/            # Z3 / ProVerif formal proofs for quantum-safe migration protocols
│   ├── regtest/           # Bitcoin Core regtest soft-fork & witness validation harnesses
│   └── redteam/           # Adversarial exploit scripts, witness-griefing DoS & attack reproductions
├── benchmarks/            # Reproducible raw JSON/CSV datasets produced by agent trials
├── debates/               # Structured transcripts of the 5-agent symposium
└── site/                  # Static frontend & live observatory data deployed to https://sitoshi.org
```

---

## The Five-Agent Council

| Agent | Role | Responsibility |
| :--- | :--- | :--- |
| **01 · Surveyor** | Cryptography & Literature Auditor | Catalogs and tests every existing PQ-Bitcoin proposal (BIP-360/P2QRH, ML-DSA, SLH-DSA, FN-DSA, XMSS, STARK aggregation, commit-reveal migration). |
| **02 · Architect** | Protocol & Soft-Fork Designer | Synthesizes surviving primitives into a minimal, backward-compatible unified Bitcoin specification. |
| **03 · Benchmarker** | Implementation & Systems Engineer | Runs real C/Rust/Python benchmarks (`liboqs`, block-weight sims, regtest harnesses) on the dedicated compute pod. |
| **04 · Red-Team** | Adversarial Cryptanalyst | Attempts to break candidate specs (quantum key-recovery races, mempool DoS, witness griefing, malleability, chain-split risks). Holds release veto power. |
| **05 · Release Editor** | Verification & Publication Scribe | Enforces reproducibility gates, tracks `5/5` sign-off, and compiles each consensus milestone into a typeset public PDF with SHA-256 verification. |

---

## Reproducing Local Benchmarks

```bash
# 1. Run the consensus block-weight & witness-discount simulator
python implementation/consensus/block_weight_sim.py

# 2. Run the Z3 formal verification check for commit-reveal quantum migration (requires z3-solver)
python implementation/formal/migration_race_z3.py

# 3. Run real NIST PQC timing benchmarks on the compute pod (requires liboqs-python)
python implementation/crypto/bench_pqc_suite.py
```

---

## License

Released under the [MIT License](LICENSE), matching Bitcoin Core.
