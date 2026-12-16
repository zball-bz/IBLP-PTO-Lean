"""Recover a purely numerical staircase calculation from the pinned IBLP030 proof.

This keeps the original line operations, actual Board.Arc and Stair.
The input data have no ranking or graph hypothesis. They are supplied
by theorems in the local arithmetic model.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

EXPECTED = "28b8869f9dbaaa5b11a345910c929b152cf422ac64396d96023313d407ccc146"
HEADER = """import IBLP030

/-!
Pure numerical part of the staircase proof by hzyhhzy. Derived
from IBLP030, Survey through SurveyRaw, with a smaller interface.
https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean
Regenerate with main-next/survey.py. No abstract Gamma or reflection
is used below. The proof of the new hypotheses is in PanelStair.
-/
set_option autoImplicit false

namespace IBLP.WF030
open Board Block Pos

structure VisiblePart (k : Block) (s t : Board) : Prop extends k.SetUp where
  cap : k.P≤s.nxt
  raw : t.raw=k.front s.nxt
  endLine : t.nxt=k.φ s.nxt
  hits : k.Hits s.raw.length
  targetRows : Rows t.raw
  path : ∀ {i j}, s.edge i j → t.Arc (k.φ i) (k.mid s t j) (k.φ j)

structure NumericSurvey (k : Block) (s t : Board) (a u m : Nat) (R : Nat → Line) :
    Prop extends Stair s a u m R where
  got : VisiblePart k s t
  startEdge : t.edge (k.φ a) (k.φ u)
  endAt' : t.tip=k.φ s.tip
  sub : s.raw++deck R m <+: k.X.dropLast

variable {s t : Board} {k : Block} {a u m i l x y b : Nat} {R : Nat → Line}

"""
# One-based, inclusive ranges. Common Block and FamilyData lemmas
# and the already imported numerical definitions are not redeclared.
SLICES = [(13446,13465), (13471,13599), (13636,13683), (13704,13836),
          (13841,13896), (13905,13940)]

def make(src):
    if sha256(src).hexdigest() != EXPECTED:
        raise ValueError("unexpected IBLP030.lean digest")
    lines = src.decode().splitlines(keepends=True)
    core = "".join("".join(lines[a-1:b]) for a,b in SLICES)
    core = core.replace("Survey", "NumericSurvey").replace("d.got.out.rows", "d.got.targetRows")
    return (HEADER + core + """
#print axioms IBLP.WF030.NumericSurvey.stair
#print axioms IBLP.WF030.NumericSurvey.assembles
""").encode()

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    result=make(a.source.read_bytes())
    if a.check:
        if result!=a.output.read_bytes():
            p.error("staircase calculation does not match the pinned source")
    else:
        if a.source.resolve()==a.output.resolve():
            p.error("refusing to overwrite the source")
        a.output.write_bytes(result)
    print(sha256(result).hexdigest(),a.output)

if __name__=="__main__":
    main()
