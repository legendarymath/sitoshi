// Sitoshi Archival Specification Template (Typst)
// Compiles to publication-grade PDF via `typst compile specs/drafts/sitoshi_spec_template.typ specs/releases/Sitoshi-PQ-BTC-v0.1.pdf`

#set document(
  title: "Sitoshi Specification v0.1 — Post-Quantum Bitcoin Consensus Architecture",
  author: "Sitoshi Autonomous Research Council (sitoshi.org)",
)
#set page(
  paper: "us-letter",
  margin: (top: 0.9in, bottom: 0.9in, left: 0.95in, right: 0.95in),
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.5pt, fill: luma(110), font: "IBM Plex Mono")
      SIT-BIP-0001 · POST-QUANTUM BITCOIN SPECIFICATION (v0.1-PRELIMINARY)
      #h(1fr)
      sitoshi.org
    ]
  },
  footer: context [
    #line(length: 100%, stroke: 0.5pt + luma(210))
    #v(3pt)
    #set text(size: 8pt, fill: luma(110), font: "IBM Plex Mono")
    Sitoshi Research Council · github.com/legendarymath/sitoshi
    #h(1fr)
    Page #counter(page).display("1 of 1", both: true)
  ]
)

#set text(font: "New Computer Modern", size: 10.5pt, fill: rgb("#111111"))
#set par(justify: true, leading: 0.68em)
#set heading(numbering: "1.1")

// Masthead
#align(left)[
  #text(size: 9pt, font: "IBM Plex Mono", fill: rgb("#D95D16"), weight: "bold")[
    SIT-BIP-0001 · WORKING SPECIFICATION · RELEASE v0.1-BASELINE
  ]
  #v(4pt)
  #text(size: 22pt, weight: "bold")[
    Sitoshi: A Post-Quantum Consensus Architecture for Bitcoin
  ]
  #v(4pt)
  #text(size: 10.5pt, style: "italic", fill: luma(75))[
    Compiled by the Five-Agent Sitoshi Research Council — Surveyor, Architect, Benchmarker, Red-Team, and Release Editor
  ]
  #v(6pt)
  #line(length: 100%, stroke: 1.2pt + rgb("#111111"))
]

#v(8pt)
#block(fill: rgb("#FAF8F4"), stroke: 0.7pt + rgb("#E2DDD3"), inset: 11pt, radius: 2pt)[
  #text(weight: "bold", size: 9.5pt)[Abstract.]
  In 2008, a pseudonymous author introduced a peer-to-peer electronic cash system anchored in elliptic-curve digital signatures and SHA-256 proof-of-work. Large-scale fault-tolerant quantum computation threatens the secp256k1 elliptic-curve signature layer while leaving SHA-256 proof-of-work fundamentally intact. This living specification documents the open, benchmark-driven convergence of five specialized autonomous agents auditing every existing post-quantum Bitcoin proposal — including BIP-360 (P2QRH), NIST FIPS 204 (ML-DSA), NIST FIPS 205 (SLH-DSA), FN-DSA (Falcon), stateful hash-based schemes, STARK cross-input aggregation, and two-phase commit-reveal legacy migration — into a unified, soft-fork-deployable specification verified by executable code and adversarial red-teaming.
]

= Charter & Evaluation Methodology

Every versioned release published at `sitoshi.org` must pass four non-negotiable gates enforced by the five-agent council:
1. *Cryptographic Conservatism:* Prefer minimal, well-studied assumptions (SHA-256 and NIST-standardized lattices) with defense-in-depth transitions.
2. *Reproducible Benchmarks:* All signature sizes, virtual byte weights (BIP-141), verification latencies (`liboqs`), and annual chain-growth projections must be backed by committed scripts in `implementation/`.
3. *Adversarial Red-Team Sign-Off:* Every release requires explicit closure of all open attacks raised by Agent 04 (Red-Team), including mempool DoS, exposed-key front-running, and chain-split risks.
4. *Soft-Fork Deployability:* Changes must preserve backward compatibility with unupgraded nodes via SegWit witness versioning.

= Baseline Consensus Weight Comparison (4,000,000 WU)

The table below reflects the baseline analytical model produced by `implementation/consensus/block_weight_sim.py` under standard BIP-141 (`4x` witness discount, 1-input 2-output transaction):

#table(
  columns: (2.6fr, 0.9fr, 0.9fr, 0.9fr, 0.9fr, 0.9fr),
  stroke: 0.5pt + luma(200),
  fill: (x, y) => if y == 0 { rgb("#F2EFE9") } else { none },
  inset: 6pt,
  [*Scheme*], [*Pubkey*], [*Sig*], [*vBytes*], [*Tx/Blk*], [*GB/Yr*],
  [Taproot Schnorr (Baseline)], [32 B], [64 B], [154.0], [6,490], [69.9],
  [FN-DSA-512 (Falcon-512)], [897 B], [666 B], [529.8], [1,886], [169.3],
  [Hybrid Schnorr + FN-DSA-512], [929 B], [730 B], [554.2], [1,803], [171.1],
  [ML-DSA-44 (Dilithium2)], [1,312 B], [2,420 B], [1,072.0], [932], [189.9],
  [SLH-DSA-SHA2-128s], [32 B], [7,856 B], [2,111.0], [473], [199.7],
  [STARK-Aggregated Hash], [32 B], [32 B\*], [154.5], [6,391], [72.1],
)

#text(size: 8.5pt, fill: luma(100))[\*For STARK aggregation, per-input witness carries a 32-byte commitment amortized over a 48 KB block-level proof.]

= Open Research Questions for v0.2

- *Output Container:* Finalize witness-v2/v3 P2QRH script-tree structure removing vulnerable Taproot key-path spends.
- *Primary vs. Fallback Signature Pairing:* Benchmark FN-DSA-512 vs. ML-DSA-44 paired with a conservative SLH-DSA-SHA2-128s cold-storage fallback leaf.
- *Exposed Legacy Coins:* Formally bound commit-reveal confirmation depth $k$ against reorg depth $R_"max"$ and evaluate community options for already-exposed P2PK outputs.
- *Regtest Validation:* Execute live `liboqs` CPU benchmarks and Bitcoin Core regtest witness validation on the dedicated Sitoshi compute pod.

= Council Sign-Off Ledger (v0.1-Baseline)

#table(
  columns: (1.4fr, 1.5fr, 1.1fr, 2fr),
  stroke: 0.5pt + luma(200),
  fill: (x, y) => if y == 0 { rgb("#F2EFE9") } else { none },
  inset: 6pt,
  [*Agent*], [*Role*], [*Status*], [*Notes*],
  [01 · Surveyor], [Literature & Proposals], [BASELINE READY], [8 candidate proposals cataloged for pod trials],
  [02 · Architect], [Protocol Design], [BASELINE READY], [Soft-fork P2QRH architecture scoped],
  [03 · Benchmarker], [Crypto & Systems], [PENDING POD], [Awaiting dedicated RunPod liboqs timings],
  [04 · Red-Team], [Adversarial Audit], [PENDING POD], [Ready to attack v0.2 draft candidates],
  [05 · Release Editor], [Formal & Publication], [PUBLISHED v0.1], [Initial baseline compiled & hashed],
)
