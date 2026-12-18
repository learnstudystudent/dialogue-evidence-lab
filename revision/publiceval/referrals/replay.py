"""Full CPU model replay. Compare bytes without writing outputs."""
from . import fit
from .audit import audit, PINS
from hashlib import sha256


def compare_only(path, data):
    h = sha256(data).hexdigest()
    if h != PINS[path.name] or path.read_bytes() != data:
        raise RuntimeError("replay mismatch " + path.name)
    return h


if __name__ == "__main__":
    audit(fit.OUT)
    original = fit.commit
    fit.commit = compare_only
    try:
        fit.run(fit.OUT)
    finally:
        fit.commit = original
    print("PASS read-only refit and exact binary replay")
