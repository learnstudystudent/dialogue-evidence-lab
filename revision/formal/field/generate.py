"""Rebuild the field-generic proof text from the seven rational modules.

This is a text transformation only. Lean checks the resulting proof independently.
"""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
FILES = "Effect Recover Criterion Observe Direct Structural Realize".split()
PREAMBLE = """import Std
/- Generated from the seven formal/dag modules by generate.py. This file
   is a self-contained proof. No import from the rational version occurs. -/
open Lean.Grind
namespace FieldEffect

variable {K : Type} [Field K]
private theorem addL (x : K) : 0 + x = x := by grind
private theorem mulL (x : K) : 1 * x = x := by grind
"""
REPLACE = [
    ("namespace Effect", "section"),
    ("end Effect", "end"),
    ("Edges V", "Edges V K"),
    ("abbrev Edges (V : Type)", "abbrev Edges (V K : Type)"),
    ("Rat.mul_eq_zero.mp", "Field.of_mul_eq_zero"),
    ("Rat.mul_comm", "CommSemiring.mul_comm"),
    ("Rat.zero_add", "addL"),
    ("Rat.one_mul", "mulL"),
    ("Rat.mul_add", "Semiring.left_distrib"),
    ("Rat.add_mul", "Semiring.right_distrib"),
    ("exact Rat.add_right_cancel _ x", "grind"),
    ("Rat.", "Semiring."),
    ("Rat", "K"),
    ("not_or", "_root_.not_or"),
    ("/-- Direct coefficients", "open Classical in\n/-- Direct coefficients"),
    ("def induced (A", "noncomputable def induced (A"),
]


def generalize():
    parts = [PREAMBLE]
    for name in FILES:
        source = (HERE.parent / "dag" / (name+".lean")).read_text(encoding="utf8")
        source = source.split("\n", 1)[1].strip()
        for old, new in REPLACE:
            source = source.replace(old, new)
        parts.append("-- " + name + "\n" + source)
    return "\n\n".join([*parts, "end FieldEffect\n"])


def width():
    parts = ["import FieldCriterion"]
    for name in ["Width", "FinalWidth"]:
        s = (HERE.parent / "dag" / (name+".lean")).read_text(encoding="utf8")
        s = re.sub(r"^import .*$", "", s, flags=re.M).strip()
        s = s.replace("SharpWidth", "FieldWidth").replace("open Effect", "open FieldEffect")
        s = s.replace("variable {n", "variable (K : Type) [Lean.Grind.Field K] {n")
        s = s.replace("Edges V", "Edges V K").replace("Edges (Fin n)", "Edges (Fin n) K")
        s = s.replace("coefficients are rational", "coefficients lie in K")
        for symbol in ["Universal", "DirectUniversal", "chain", "chain_edge", "chain_ok",
                       "reach", "climb", "low", "upper", "sharp", "direct_iff_tests", "shorten"]:
            s = re.sub(r"(?<!theorem )(?<!def )(?<!axioms )(?<!unfold )\b" + symbol +
                       r"\b(?![,\]])", symbol + " K", s)
        # 'simp [chain]' needs the field fact that 1 differs from 0.
        s = s.replace("simp [chain]", "simp [chain, Ne.symm (Lean.Grind.Field.zero_ne_one (α := K))]")
        s = s.replace("simp [chain,j,i] at clash",
                      "simp [chain,j,i, Ne.symm (Lean.Grind.Field.zero_ne_one (α := K))] at clash")
        s = s.replace("⟨?_,upper⟩", "⟨?_,upper K⟩")
        s = s.replace("direct_iff_tests K.trans", "(direct_iff_tests K).trans")
        s = s.replace("second chain K lacks", "second chain lacks")
        parts.append(s)
    return "\n\n".join(parts)+"\n"


if __name__ == "__main__":
    (HERE / "FieldCriterion.lean").write_text(generalize(), encoding="utf8", newline="\n")
    (HERE / "FieldWidth.lean").write_text(width(), encoding="utf8", newline="\n")
