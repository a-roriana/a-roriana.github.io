#!/usr/bin/env bash
# Build the blog builder through `blog/build.irq` via `irq-build`, then run it.
# Usage: ./blog/build.sh [builder options]   (e.g. -c, -f, -i, -j 8)
# Env:   IRQ_BUILD       path to `irq-build` (default: build/target/bin/irq-build)
#        IRQ_BUILD_MODE  `native` (default) or `image`
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/.." && pwd)
OUT="$HERE/target"
mkdir -p "$OUT/bin"

CC=${CC:-cc}
if [ -z "${IRQ:-}" ]; then
  if [ -x "$ROOT/lang/target/bin/stage2" ]; then
    IRQ="$ROOT/lang/target/bin/stage2"
  else
    IRQ="$ROOT/lang/result/bin/irq"
  fi
fi
if [ ! -x "$IRQ" ]; then IRQ=$(command -v irq || true); fi
if [ -z "$IRQ" ]; then echo "blog: cannot find irq (set IRQ=...)" >&2; exit 1; fi

IRQ_BUILD="${IRQ_BUILD:-$ROOT/build/target/bin/irq-build}"
if [ ! -x "$IRQ_BUILD" ]; then
  make -C "$ROOT" build-build
fi
IRQ_BUILD_MODE="${IRQ_BUILD_MODE:-native}"

export IRQ
export IRQ_CC="$CC"
export IRQ_STD_DIR="$ROOT/lang/std"
export IRQ_DOC_DIR="${IRQ_DOC_DIR:-$ROOT/doc/src}"
export IRQ_IMG_DIR="${IRQ_IMG_DIR:-$ROOT/image/src}"
export IRQ_IMG_FFI_O="${IRQ_IMG_FFI_O:-$OUT/obj/img__img-ffi.o}"
export IRQ_BUILD_DIR="$ROOT/build/src"
export IRQ_RUNTIME_O="$ROOT/build/target/obj/irq_runtime.o"

# Incrementally build `blog/target/bin/blog` via `irq-build`.
(
  cd "$HERE"
  IRQ_LD_EXTRA="" "$IRQ_BUILD" --mode "$IRQ_BUILD_MODE"
)

# The builder's defaults (`blog/src` -> `blog/out`) are relative to the
# repository root, where the historical invocation ran.
cd "$ROOT"
exec "$OUT/bin/blog" "$@"
