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
        # (skipped on dense instances, where it essentially never fires)
        avg_deg = sum(len(elem_sets[e]) for e in range(U)) / max(1, alive.bit_count())
        if avg_deg <= 6.0:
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
        gains = [(s & uncovered).bit_count() for s in sets]
        chosen = []
        pending = first
        while uncovered:
            if pending >= 0:
                best = pending
                pending = -1
            else:
                best = gains.index(max(gains))
            chosen.append(best)
            newly = sets[best] & uncovered
            uncovered ^= newly
            while newly:
                b = newly & -newly
                for si in elem_sets[b.bit_length() - 1]:
                    gains[si] -= 1
                newly ^= b
            gains[best] = 0
        # drop redundant sets
        counts = [0] * n
        for si in chosen:
            mm = sets[si]
            while mm:
                b = mm & -mm
                counts[b.bit_length() - 1] += 1
                mm ^= b
        kept = 0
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
                kept += 1
        return kept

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

    # packing lower bound at the root
    m = full
    c = 0
    while m:
        c += 1
        e = (m & -m).bit_length() - 1
        m &= ~cover_union[e]
    if c > lb:
        lb = c
    if lb >= ub:
        return forced + ub

    # a few greedy variants only if they might close the gap to lb
    if ub - lb <= 2:
        by_size = sorted(range(len(sets)), key=lambda si: -sets[si].bit_count())
        for si in by_size[:10]:
            g = greedy(full, si)
            if g < ub:
                ub = g
                if ub <= lb:
                    return forced + ub

    # ---- iterative-deepening decision search ----------------------------
    # chunk tables: wsum of any mask via 8-bit lookups
    wp = w + [0.0] * (40 - n)
    wtables = []
    for base in range(0, 40, 8):
        tab = [0.0]
        for e in range(base, base + 8):
            we = wp[e]
            tab = tab + [t + we for t in tab]
        wtables.append(tab)
    branch_masks = [[sets[si] for si in elem_sets[e]] for e in range(n)]
    branch_by_bit = {1 << e: branch_masks[e] for e in range(n)}
    cover_by_bit = {1 << e: cover_union[e] for e in range(n)}
    caps = [prefix[r if r < len(prefix) else -1] for r in range(ub + 1)]
    fail = {}
    sys.setrecursionlimit(10000)
    prefix_len = len(prefix)

    def dfs(uncovered, r, pop, fail=fail, fail_get=fail.get,
            branch_by_bit=branch_by_bit, cover_by_bit=cover_by_bit,
            t0=wtables[0], t1=wtables[1], t2=wtables[2], t3=wtables[3],
            t4=wtables[4], caps=caps):
        # caller guarantees uncovered != 0, r >= 1, pop <= prefix[r],
        # dual + packing bounds pass, and no memo hit
        branches = [(-(new := s & uncovered).bit_count(), new)
                    for s in branch_by_bit[uncovered & -uncovered]]
        branches.sort()
        kept_new = []
        r1 = r - 1
        cap = caps[r1]
        for neg_gain, new in branches:
            dominated = False
            for knew in kept_new:
                if new | knew == knew:
                    dominated = True
                    break
            if dominated:
                continue
            kept_new.append(new)
            child = uncovered ^ new
            if not child:
                return True
            if not r1:
                continue
            child_pop = pop + neg_gain
            if child_pop > cap:
                continue
            if fail_get(child, -1) >= r1:
                continue
            wsum = (t0[child & 255] + t1[(child >> 8) & 255]
                    + t2[(child >> 16) & 255] + t3[(child >> 24) & 255]
                    + t4[child >> 32])
            if wsum > r1 + 1e-6:
                continue
            m = child
            c = 0
            while m:
                c += 1
                if c > r1:
                    break
                m &= ~cover_by_bit[m & -m]
            if c > r1:
                continue
            if dfs(child, r1, child_pop):
                return True
        if r > fail.get(uncovered, -1):
            fail[uncovered] = r
        return False

    for k in range(lb, ub):
        if n <= prefix[k if k < prefix_len else -1] and dfs(full, k, n):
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
