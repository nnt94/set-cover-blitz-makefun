import os
import sys
from math import ceil

# Exact set cover: reductions (essential / dominated sets / dominated
# elements), a dual-ascent fractional-packing lower bound, greedy upper
# bound, then iterative-deepening DFS branching on the uncovered element
# with fewest covering sets, with packing + dual + size-prefix pruning
# and a fail memo on the uncovered mask.


def solve_case(U, masks):
    if U == 0:
        return 0
    full = (1 << U) - 1
    masks = list({m & full for m in masks if m & full})
    union = 0
    for m in masks:
        union |= m
    if union != full:
        return -1

    forced = 0
    alive = full  # elements still needing cover
    # ---- reduction loop -------------------------------------------------
    while True:
        masks = [m & alive for m in masks]
        masks = list({m for m in masks if m})
        if not alive:
            return forced
        # element -> list of set indices, degree
        elem_sets = [[] for _ in range(U)]
        for si, m in enumerate(masks):
            mm = m
            while mm:
                b = mm & -mm
                elem_sets[b.bit_length() - 1].append(si)
                mm ^= b
        # essential elements: degree 1 -> its set is in every cover
        ess = set()
        impossible = False
        mm = alive
        while mm:
            b = mm & -mm
            e = b.bit_length() - 1
            d = len(elem_sets[e])
            if d == 0:
                impossible = True
                break
            if d == 1:
                ess.add(elem_sets[e][0])
            mm ^= b
        if impossible:
            return -1
        if ess:
            covered = 0
            for si in ess:
                covered |= masks[si]
            forced += len(ess)
            alive &= ~covered
            masks = [m for i, m in enumerate(masks) if i not in ess]
            continue
        # dominated elements: a is redundant if some b != a has
        # sets(b) subset of sets(a) (covering b then covers a).
        # Candidates a for a given b lie in the intersection of b's sets.
        elem_mask = [0] * U  # bitmask over set indices
        for e in range(U):
            v = 0
            for si in elem_sets[e]:
                v |= 1 << si
            elem_mask[e] = v
        drop_elem = 0
        mm = alive
        while mm:
            b = mm & -mm
            e = b.bit_length() - 1
            mm ^= b
            inter = full
            for si in elem_sets[e]:
                inter &= masks[si]
            inter &= alive & ~b
            while inter:
                bb = inter & -inter
                a = bb.bit_length() - 1
                inter ^= bb
                if elem_mask[e] | elem_mask[a] == elem_mask[a] and (
                    elem_mask[e] != elem_mask[a] or e < a
                ):
                    drop_elem |= bb
        if drop_elem:
            alive &= ~drop_elem
            continue
        # dominated sets: drop a set that is a subset of another.
        # Candidate dominators must contain the set's rarest element.
        drop_set = set()
        for si, m in enumerate(masks):
            # rarest element of m
            best_e = -1
            best_d = 10 ** 9
            mm = m
            while mm:
                b = mm & -mm
                e = b.bit_length() - 1
                d = len(elem_sets[e])
                if d < best_d:
                    best_d = d
                    best_e = e
                mm ^= b
            for sj in elem_sets[best_e]:
                if sj != si and m | masks[sj] == masks[sj]:
                    if m != masks[sj] or sj < si:
                        drop_set.add(si)
                        break
        if drop_set:
            masks = [m for i, m in enumerate(masks) if i not in drop_set]
            continue
        break

    # ---- compact remap: elements sorted by degree ascending -------------
    # (so the lowest set bit of `uncovered` is a min-degree element)
    elems = []
    mm = alive
    while mm:
        b = mm & -mm
        elems.append(b.bit_length() - 1)
        mm ^= b
    deg = [0] * U
    for m in masks:
        mm = m
        while mm:
            b = mm & -mm
            deg[b.bit_length() - 1] += 1
            mm ^= b
    elems.sort(key=lambda e: deg[e])
    remap = [0] * U
    for new, old in enumerate(elems):
        remap[old] = 1 << new
    n = len(elems)
    sets = []
    for m in masks:
        v = 0
        mm = m
        while mm:
            b = mm & -mm
            v |= remap[b.bit_length() - 1]
            mm ^= b
        if v:
            sets.append(v)
    sets = list(set(sets))
    full = (1 << n) - 1
    elem_sets = [[] for _ in range(n)]
    for si, s in enumerate(sets):
        mm = s
        while mm:
            b = mm & -mm
            elem_sets[b.bit_length() - 1].append(si)
            mm ^= b
    cover_union = [0] * n  # union of sets containing e (for packing bound)
    for e in range(n):
        v = 0
        for si in elem_sets[e]:
            v |= sets[si]
        cover_union[e] = v

    # ---- greedy upper bound ---------------------------------------------
    def greedy(uncovered, first=-1):
        cnt = 0
        chosen = []
        if first >= 0:
            chosen.append(first)
            uncovered &= ~sets[first]
            cnt = 1
        while uncovered:
            best = -1
            best_gain = 0
            for si, s in enumerate(sets):
                g = (s & uncovered).bit_count()
                if g > best_gain:
                    best_gain = g
                    best = si
            chosen.append(best)
            uncovered &= ~sets[best]
            cnt += 1
        # drop redundant sets
        counts = [0] * n
        for si in chosen:
            mm = sets[si]
            while mm:
                b = mm & -mm
                counts[b.bit_length() - 1] += 1
                mm ^= b
        kept = []
        for si in chosen:
            mm = sets[si]
            redundant = True
            while mm:
                b = mm & -mm
                if counts[b.bit_length() - 1] < 2:
                    redundant = False
                    break
                mm ^= b
            if redundant:
                mm = sets[si]
                while mm:
                    b = mm & -mm
                    counts[b.bit_length() - 1] -= 1
                    mm ^= b
            else:
                kept.append(si)
        return len(kept)

    ub = greedy(full)

    # ---- dual-ascent lower bound ----------------------------------------
    # weights w_e >= 0 with sum_{e in s} w_e <= 1 for every set s;
    # then any cover needs >= sum_e w_e sets.
    orders = [
        list(range(n)),                      # degree ascending (remapped)
        list(range(n - 1, -1, -1)),          # degree descending
        sorted(range(n), key=lambda e: cover_union[e].bit_count()),
    ]
    best_w = None
    best_total = -1.0
    for order in orders:
        w = [0.0] * n
        slack = [1.0] * len(sets)
        for e in order:
            delta = 1.0
            for si in elem_sets[e]:
                if slack[si] < delta:
                    delta = slack[si]
            if delta > 0.0:
                w[e] = delta
                for si in elem_sets[e]:
                    slack[si] -= delta
        total = sum(w)
        if total > best_total:
            best_total = total
            best_w = w
    w = best_w
    lb = ceil(best_total - 1e-9)

    # size-prefix bound: sum of the r largest set sizes must reach n
    sizes = sorted((s.bit_count() for s in sets), reverse=True)
    prefix = [0]
    for s in sizes:
        prefix.append(prefix[-1] + s)
    r = 0
    while prefix[r] < n:
        r += 1
    if r > lb:
        lb = r

    if lb >= ub:
        return forced + ub

    # a few greedy variants only if they might close the gap to lb
    if ub - lb <= 2:
        by_size = sorted(range(len(sets)), key=lambda si: -sizes[0] if False else -sets[si].bit_count())
        for si in by_size[:10]:
            g = greedy(full, si)
            if g < ub:
                ub = g
                if ub <= lb:
                    return forced + ub

    # ---- iterative-deepening decision search ----------------------------
    fail = {}
    sys.setrecursionlimit(10000)

    def dfs(uncovered, r, wsum):
        if not uncovered:
            return True
        if r == 0:
            return False
        if wsum > r + 1e-6:
            return False
        if uncovered.bit_count() > prefix[r if r < len(prefix) else -1]:
            return False
        # packing bound: greedily pick elements no two of which share a set
        m = uncovered
        c = 0
        while m:
            c += 1
            if c > r:
                return False
            e = (m & -m).bit_length() - 1
            m &= ~cover_union[e]
        prev = fail.get(uncovered, -1)
        if prev >= r:
            return False
        e = (uncovered & -uncovered).bit_length() - 1
        branches = []
        for si in elem_sets[e]:
            s = sets[si]
            new = s & uncovered
            branches.append((new.bit_count(), s, new))
        # drop branches dominated by another branch's new coverage
        branches.sort(key=lambda t: -t[0])
        kept = []
        for gain, s, new in branches:
            dominated = False
            for _, _, knew in kept:
                if new | knew == knew:
                    dominated = True
                    break
            if not dominated:
                kept.append((gain, s, new))
        for gain, s, new in kept:
            wnew = 0.0
            mm = new
            while mm:
                b = mm & -mm
                wnew += w[b.bit_length() - 1]
                mm ^= b
            if dfs(uncovered & ~s, r - 1, wsum - wnew):
                return True
        if r > prev:
            fail[uncovered] = r
        return False

    for k in range(lb, ub):
        if dfs(full, k, best_total):
            return forced + k
    return forced + ub


def solve(data):
    nums = list(map(int, data.split()))
    if not nums:
        return b""
    t = nums[0]
    i = 1
    out = []
    for _ in range(t):
        if i >= len(nums):
            break
        U = nums[i]
        M = nums[i + 1]
        i += 2
        masks = []
        for _ in range(M):
            k = nums[i]
            i += 1
            m = 0
            for _ in range(k):
                e = nums[i]
                i += 1
                if 0 <= e < U:
                    m |= 1 << e
            masks.append(m)
        out.append(str(solve_case(U, masks)))
    return ("\n".join(out) + "\n").encode()


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR")
    if in_dir:
        names = [f for f in os.listdir(in_dir) if f.endswith(".in")]
        if names:
            name = sorted(names)[0]
            with open(os.path.join(in_dir, name), "rb") as fh:
                data = fh.read()
            result = solve(data)
            out_path = os.path.join(out_dir or "/output", name[:-3] + ".out")
            with open(out_path, "wb") as fh:
                fh.write(result)
            return
    if os.path.isdir("/input"):
        names = [f for f in os.listdir("/input") if f.endswith(".in")]
        if names:
            name = sorted(names)[0]
            with open(os.path.join("/input", name), "rb") as fh:
                data = fh.read()
            result = solve(data)
            with open(os.path.join("/output", name[:-3] + ".out"), "wb") as fh:
                fh.write(result)
            return
    data = sys.stdin.buffer.read()
    sys.stdout.buffer.write(solve(data))


if __name__ == "__main__":
    main()
