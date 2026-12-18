"""Exact independent check of the two column updates, no solver imports."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate, combinations, product
from math import isqrt, lcm


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def simplex(raw):
    """Enumerate all nonempty supports to get the KKT multiplier."""
    threshold = max((sum(group)-1)/r for r in range(1, len(raw)+1)
                    for group in combinations(raw, r))
    answer = tuple(max(F(0), x-threshold) for x in raw)
    require(sum(answer) == 1, raw)
    return answer


def shifted(s, z, G):
    """Evaluate every shift on a full common denominator grid, earlier first."""
    denominator = lcm(*(v.denominator for v in s))
    cumulative = [int(v*denominator*G) for v in accumulate(s)]
    grid_z = [int(v*G) for v in z]
    require(all((v*G)%1 == 0 for v in z), z, G)
    best = None
    for k in range(denominator):
        prefix = [0] + [(x+k)//denominator for x in cumulative]
        proposal = tuple(v-u for u, v in zip(prefix, prefix[1:]))
        val = dot(proposal, grid_z)
        if best is None or val > best:
            best, answer = val, proposal
    return tuple(F(v,G) for v in answer)


@lru_cache(maxsize=1024)
def update(gz, gs, q, L, G):
    z = tuple(min(F(1), max(F(0), F(1,2) + F(q,2*L)*v)) for v in gz)
    grid_z = tuple(F((v*G)//1,G) for v in z)
    s = simplex(tuple(F(1,len(gs)) + v*F(1,q*L) for v in gs))
    return grid_z, shifted(s, grid_z, G)


def rounding_check():
    """Maximise local rounding error over p-simplex and prefix x exactly."""
    count, worst_z, worst_s = 0, F(0), F(0)
    for d in range(1, 5):
        grid = list(product((F(0), F(1,3), F(2,3), F(1)), repeat=d))
        for s, z, G in product([v for v in grid if sum(v) == 1], grid, range(1,6)):
            zz = tuple(F((v*G)//1,G) for v in z)
            ss = shifted(s, zz, G)
            require(min(ss) >= 0 and sum(ss) == 1 and all((v*G)%1 == 0 for v in ss), ss)
            require(dot(ss, zz) >= dot(s, zz), s, z, G)
            delta = tuple(v-w for v, w in zip(z, zz))
            ds = tuple(v-w for v, w in zip(ss, s))
            ez = max(delta) - dot(ss, delta)
            es = max(accumulate(ds, initial=F(0))) - dot(ds, zz)
            require(max(ez, es)*G < 1, s, z, G)
            count += 1
            worst_z, worst_s = max(worst_z, G*ez), max(worst_s, G*es)
    return dict(columns=count, max_G_error_z=str(worst_z), max_G_error_s=str(worst_s))


def trajectory_check(d):
    """Visit all length-four histories, even if responses are not optimal."""
    L, G, q = 2, 4, 1 + isqrt(d-1)
    pp = [p for p in product((0, 2, 4), repeat=d) if sum(p) == G]
    xx = [(G,)*k + (0,)*(d-k) for k in range(d+1)]
    histories = 0
    worst_z = worst_s = worst_sum = 0
    # Accumulated gradient units 1/G, linear payoff units 1/G^2.
    def visit(step, gz, gs, az, ass):
        nonlocal histories, worst_z, worst_s, worst_sum
        if step == L*L:
            rz = G*sum(max(0,v) for v in gz)-az
            rs = G*max(gs)-ass
            histories += 1
            worst_z, worst_s = max(worst_z, rz), max(worst_s, rs)
            worst_sum = max(worst_sum, rz+rs)
            return
        z, s = update(tuple(F(v,G) for v in gz), tuple(F(v,G) for v in gs), q, L, G)
        z, s = tuple(int(v*G) for v in z), tuple(int(v*G) for v in s)
        for p in pp:
            dz = tuple(x-y for x,y in zip(p,s))
            nz = tuple(x+y for x,y in zip(gz,dz))
            next_az = az + dot(z, dz)
            for x in xx:
                ds = tuple(v-w for v,w in zip(z,x))
                ns = tuple(v+w for v,w in zip(gs,ds))
                visit(step+1, nz, ns, next_az, ass+dot(s, ds))
    visit(0, (0,)*d, (0,)*d, 0, 0)
    require(histories == (len(pp)*len(xx))**(L*L), d)
    scale = G*G*L*L
    z_bound = F(d,4*q*L)+F(q,2*L)+F(1,G)
    s_bound = F((d-1)*q,2*d*L)+F(d,2*q*L)+F(1,G)
    require(F(worst_z,scale) <= z_bound and F(worst_s,scale) <= s_bound, d)
    return dict(d=d, histories=histories, z_max=str(F(worst_z,scale)),
                s_max=str(F(worst_s,scale)), joint_max=str(F(worst_sum,scale)),
                z_bound=str(z_bound), s_bound=str(s_bound))


def audit():
    return dict(rounding=rounding_check(), histories=[trajectory_check(d) for d in range(1,4)])


if __name__ == "__main__":
    print(audit())
