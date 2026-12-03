# Upper-Bound Flip-Graph Solvers (`upper_bounds/`)

MIT-licensed multi-threaded flip-graph search solvers over $\mathbb{F}_2$ (`flip_f2.c`) and $\mathbb{F}_3$ (`flip_f3.c`).

## Features

1. **Atomic $2 \to 3$ Plus-Transitions**:
   - Over $\mathbb{F}_2$: $a_1 b_1 c_1 + a_2 b_2 c_2 = a_1 b_1 (c_1 \oplus c_2) + a_1 (b_1 \oplus b_2) c_2 + (a_1 \oplus a_2) b_2 c_2$ across all 6 axis permutations, escaping rigid $0$-pair local minima.
   - Over $\mathbb{F}_3$: $a_1 b_1 c_1 + a_2 b_2 c_2 = a_1 b_1 (c_1 - \alpha c_2) + a_1 (\alpha b_1 - \beta b_2) c_2 + (\beta a_1 + a_2) b_2 c_2$ for $\alpha, \beta \in \{1, 2\}$ and all 6 axis permutations.
2. **Full Gaussian Reduction**: Iteratively eliminates zero terms and collapses any $k \to k-1$ linear dependence along shared $u$, $v$, or $w$ factors (up to $128$ terms via 2-word `Mask128` in `flip_f2.c`, and projective $\mathbb{F}_3$ elimination in `flip_f3.c`).
3. **Genuine Exploration Accounting**: Order-independent 3-word `splitmix64` scheme hash with a per-thread $2^{22}$-bit ($512\text{ KiB}$) 2-hash Bloom filter (`distinct_sum` stays exact `1`/thread on NO-OPs and never overcounts revisits).
4. **Adaptive Plateau & Elite Pool**: 64-entry equal-rank elite pool with configurable `--plateau` restart budget and dynamic `MoveBuf` (no truncation up to `MAXR = 96`, `MAXD = 24`).
5. **Native Repo I/O**: Supports `--problem` (`P<n>`, `T<n>`, `C<n>`, `Cneg<n>`, `M<n>_<l>`), auto-detected JSON or legacy text `--init`, schoolbook default when `--init` is omitted, atomic 9-key JSON `--out` compatible with `verify.py`, and `--tensor` fallback for arbitrary 3-tensors.

## Build

```bash
gcc -O3 -march=native -Wall -Wextra -Werror -pthread upper_bounds/flip_f2.c -o flip_f2
gcc -O3 -march=native -Wall -Wextra -Werror -pthread upper_bounds/flip_f3.c -o flip_f3
```

## Examples

```bash
# Cold schoolbook search on F_2: T_8
./flip_f2 --problem T8 --out T8_out.json --threads 16 --sec 30 --seed 1

# Warm search from an existing scheme JSON on F_2: M(6,9)
./flip_f2 --init schemes/F2/M6_9_r17.json --out M6_9_best.json --threads 16 --sec 60 --maxplus 2

# Warm search on F_3: T_9
./flip_f3 --init schemes/F3/T9_r23.json --out T9_best.json --threads 16 --sec 30 --maxplus 2

# Verify any emitted JSON scheme
python3 verify.py --selftest T8_out.json
```

## License

MIT License (see repository root `LICENSE`).
