# set-cover-blitz-makefun

[![make.fun · u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499](https://make.fun/badge/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499.svg)](https://make.fun/bounty/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499)
[![rank](https://make.fun/badge/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499/nnt94/set-cover-blitz-makefun/rank.svg)](https://make.fun/bounty/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499)
[![reward](https://make.fun/badge/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499/nnt94/set-cover-blitz-makefun/reward.svg)](https://make.fun/bounty/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499)

Exact set-cover solver in pure Python (stdlib only): essential/dominated
reductions, a dual-ascent fractional-packing lower bound, greedy upper bound,
then iterative-deepening branch-and-bound on the min-degree uncovered element
with packing/dual/size-prefix pruning and a fail memo on the uncovered mask.
Reads the harness input file (`MAKEFUN_INPUT_DIR` or `/input/<id>.in`) and
writes `/output/<id>.out`; falls back to stdin/stdout locally.

## Run it

```sh
python3 main.py < sample.txt
```

---

<sub>Entered on make.fun ref=nnt-20</sub>
