# Checker environment lean-4.36.0-kit-0.2.0 (DESIGN.md §3.2): the official Lean 4.36.0 release, Node (for the
# kit's spec-gen.mjs) and lean-solana-kit v0.2.0 (Kit, Spec; lean-svm 0b534f9) built read-only under /opt/env/kit,
# so that no check needs the network. env_hash = the image's sha256 digest (checker/envs.json).
ARG LEAN_VERSION=4.36.0
ARG LEAN_SHA256=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
ARG KIT_REV=490190a5da8e195a93a172203863c15a6e5abf7f

FROM debian:bookworm-slim@sha256:e67eeead736ff7bbe258ef088bff683635c561b1fcfefad0806c1df4ab49ce0e AS lean
ARG LEAN_VERSION
ARG LEAN_SHA256
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl zstd \
 && curl -fsSL -o /lean.tar.zst https://github.com/leanprover/lean4/releases/download/v$LEAN_VERSION/lean-$LEAN_VERSION-linux.tar.zst \
 && echo "$LEAN_SHA256  /lean.tar.zst" | sha256sum -c - \
 && mkdir -p /opt/lean && tar --zstd -xf /lean.tar.zst -C /opt/lean --strip-components=1 && rm /lean.tar.zst

FROM debian:bookworm-slim@sha256:e67eeead736ff7bbe258ef088bff683635c561b1fcfefad0806c1df4ab49ce0e
ARG KIT_REV
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates git nodejs \
 && rm -rf /var/lib/apt/lists/* && git config --system safe.directory '*'
COPY --from=lean /opt/lean /opt/lean
ENV PATH=/opt/lean/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin HOME=/tmp
RUN git clone -q https://github.com/Lean-Client/lean-solana-kit /opt/env/kit && cd /opt/env/kit \
 && git checkout -q "$KIT_REV" && LEAN_NUM_THREADS=4 nice -n 19 lake build Kit Spec \
 && rm -rf .git .lake/packages/*/.git/objects/pack/*.pack.tmp \
 && chmod -R a+rX,go-w /opt/env
LABEL org.opencontainers.image.source=https://github.com/Lean-Client/lean-proofs
LABEL org.opencontainers.image.description="Lean Proof Market checker environment: Lean 4.36.0, lean-solana-kit v0.2.0"
WORKDIR /job
