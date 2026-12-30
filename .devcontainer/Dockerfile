FROM mcr.microsoft.com/devcontainers/base:trixie

ENV DEBIAN_FRONTEND=noninteractive

# Build, cross-target, test, and example dependencies for Millipede (x86-64, AArch64, RV64/RV32,
# Mach-O via ld64.lld-19, PE/COFF via lld-link/wine, WireGuard boringtun harness via cargo).
RUN apt-get update && apt-get install -y --no-install-recommends \
    build-essential \
    binutils \
    bc \
    file \
    tokei \
    pkg-config \
    curl \
    ca-certificates \
    xz-utils \
    zstd \
    gzip \
    lz4 \
    jq \
    ripgrep \
    python3 \
    python3-venv \
    clang \
    clang-19 \
    lld \
    lld-19 \
    llvm \
    llvm-19 \
    gcc-aarch64-linux-gnu \
    binutils-aarch64-linux-gnu \
    libc6-dev-arm64-cross \
    gcc-riscv64-linux-gnu \
    binutils-riscv64-linux-gnu \
    libc6-dev-riscv64-cross \
    qemu-user \
    liblz4-dev \
    libssl-dev \
    openssh-client \
    openssh-server \
    cargo \
    rustc \
    wine \
    && rm -rf /var/lib/apt/lists/*

USER vscode

# Install elan (Lean toolchain manager) and uv (used by scripts/agent/leanq).
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none --no-modify-path \
    && curl -LsSf https://astral.sh/uv/install.sh | env UV_NO_MODIFY_PATH=1 sh \
    && mkdir -p /home/vscode/tools/bin \
    && ln -sf /home/vscode/.local/bin/uv /home/vscode/tools/bin/uv

# Keep ~/.local/bin ahead of ~/.elan/bin so the cgroup shims wrap direct lake/lean calls.
ENV PATH="/home/vscode/.local/bin:/home/vscode/.elan/bin:${PATH}"

# Build and install lean-fmt matching lean-toolchain (v4.35.0) into ~/.local/bin.
RUN git clone --depth 1 --branch v4.35.0 https://github.com/jcreinhold/lean-fmt.git /tmp/lean-fmt \
    && make -C /tmp/lean-fmt install PREFIX=/home/vscode/.local \
    && rm -rf /tmp/lean-fmt
