# Requiem: expanded proof checkpoint

This is not a proof of the full Erdős–Straus conjecture. For every integer n ≥ 2,
that conjecture requires positive x,y,z with 4/n=1/x+1/y+1/z. Cross multiplication
gives 4xyz=n(xy+xz+yz), with no integer division in the statement.

Use Lean 4.19.0 and run `bash check.sh`. Set `LEAN` to the path of the compiler
if necessary. This rebuilds the package from source using only Std.
Axiom reports are included. No compiled objects are included.

- **Goal9240 / Channels9240:** precise equivalent remaining task on the 34
  possible prime classes from Ionascu–Wilson, Theorem 4. For each such prime p,
  find p<4x≤3p and d>0 dividing x² with 4x−p dividing d+x or 4d+1.
- **PAdicSplit / TwoChannels / BridgeWave2:** divisibility of a solution's
  denominators, two constructive channels, and equivalence of a Type II
  witness to a decomposition with two denominators divisible by the prime.
- **TypeIIDescent / PruneTypeII / CutoffSharp:** exact Type II pruning. If a witness
  exists, a globally least modulus R for p≡1 mod24 satisfies 5R≤2p+1.
  The hypothesis of existence is indispensable. Bounds on that search do
  not establish that it succeeds or exclude the one-multiple channel.
- **AdaptiveLift:** a particular adaptive construction provably fails on
  specified residues. This does not disprove the conjecture.
- **CertificateOptimized / Nine / ExactBridge:** a Lean certificate for the
  known 28th-try prime. Exactly nine sorted completions occur at its least
  denominator, or 54 ordered triples attaining that minimum.
- **Shift23.md:** informal fixed-shift analysis, not part of the Lean build.

Classical congruence reduction: https://www.csm.ro/reviste/Revue_Mathematique/pdfs/2011/1/Ionascu.pdf
Prior divisor criterion: https://arxiv.org/abs/2403.16047
Known offset record: https://oeis.org/A400619

None of the above is presented as a novelty claim. The missing step is
a uniform existence proof, or a proved counterexample to the conjecture.
