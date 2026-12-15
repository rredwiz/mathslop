#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
for module in Target Reduction FactorPair Requiem Reduction9240 Goal9240 Channels9240 SharpBound TwoChannels TypeIIDescent BridgeWave2 AdaptiveLift PruneTypeII CutoffSharp HyperbolaSearch Factor24 PAdicSplit NoPrimeSquare PrimeChannelsComplete CertificateOptimized Nine ExactBridge; do
 echo "=== ${module} ==="
 "${LEAN:-lean}" -j2 -o "$module.olean" "$module.lean"
done
