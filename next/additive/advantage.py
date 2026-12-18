"""Certify an advantage over every pure strategy using integrality alone."""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import argparse
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import scheme
import flex


def prove(report):
    details = flex.check(report) if "count_cap" in report else scheme.check(report)
    unit = report["projection"]["resolution"]
    eta = F(report["projection"]["loss_error_bound"])
    total = sum(report["input"]["start_mass"])
    mixed_lower = max(F(0),F(details["projected_lower_raw"]))
    lower_original,upper = map(F,details["original_value_bounds"])
    pure_via_projection = F(ceil(unit*mixed_lower),unit)-eta
    lower = max(pure_via_projection,lower_original)
    # Each original pure loss is itself a multiple of 1/total, even if the
    # projection argument above was the stronger lower bound.
    pure_floor = F(ceil(total*lower),total)
    return dict(pure_loss_at_least=str(pure_floor),strategy_loss_at_most=str(upper),
                proved_strict=pure_floor>upper,
                guaranteed_decrease=str(pure_floor-upper) if pure_floor>upper else None)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path",nargs="?",help="scheme.py or flex.py report")
    args=parser.parse_args()
    target = Path(args.path) if args.path else HERE.parent/"additive_stress/medium_certificate.json"
    report = json.loads(target.read_bytes())
    outcome=prove(report)
    if not args.path:
        assert outcome==dict(pure_loss_at_least="1/12",strategy_loss_at_most="19/256",
                             proved_strict=True,guaranteed_decrease="7/768")
    print(json.dumps(outcome,indent=2))
