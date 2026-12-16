#!/usr/bin/env python3
"""Extract the finite-table lemmas over the iBLP leaf interface.

Pass the WO-PTO-Lean checkout as the first argument. Without --check
this regenerates the named files below. Verify all input hashes before
writing anything. The generated modules are normal Lean source.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path

COMMIT = "b4dc2463930f30eea58652e6055ad94e9380e1be"
PINS = {
    "TableHeads": "5a7861d7e7575656752d623fc92cfa8e5f90e3881e8da624c88e736cafbdd421",
    "TableRead": "1b3a413c607e45e246db6cd14550111f00ad680138e55a2d279d13bf3ef2e945",
    "TableSelf": "001657f73065157f8d07c30fce343c58af0bfcc0cedc5443e29bede242c06500",
    "TableLanding": "5e55a0a0ad29ecc6398560aa2ffad16810017f30ed2e31e2df79b6b7dce4c374",
    "TableRight": "ba022f69cec3e53e98562dff7bcb84cfdc606e41d0398abbc92a63fbe6e40880",
    "TableSeam": "a1a8d504fc76cf3698c9a511b90e1f1677b3b0ef839c54aa56d439d251aa3a22",
    "TableStart": "7bc9155a61f0e323b2b69dc23cb349201ed471c76fd2dedb210c363123181a86",
    "TableClean": "fdf3ba569c4b114efd52284dce53133fe31c6257f8bc96481ce945ad7b5fd488",
    "TableAugment": "a9ec39b87c0f4b30122e99970547c932c43cee94c541ed9a2a9ba1c96fcf16eb",
    "TableSaturate": "97007b8f77fbff2597b723f32cb195f9b9a40d30268fa58c12385c4e96a53e5b",
    "TableIssue": "9c51534755a51b5541a918457a9e05a584c2d39425ef1a064c88fdd8072d0212",
    "TableReceipt": "c8a1527b8d72c85aae06f44f65b02202d9c5ed9b542cce0a86a09f605a7d7265",
    "TableRegister": "2f57038345b8d4754767f97a7264b6b3b3985cf4248093be86c41e1e6422adcd",
    "RowAddress": "24402bf9d9988ed7a5e0b4d872243989460914658e9431e1020ac9389986cdf5",
    "RowReport": "9c051382d92f1e257386e272a54b22755c4f8338e693c012c3a9947c103aa9aa",
    "RowNested": "6fec7bf478d4071721f486a680410830c1de1909b89b69680f1173c13233a15e",
    "TableDiscipline": "c330846481d6adb200858a9a4688fcff43c8035d25556c9ffbc58e1785a3aa80",
    "TablePrepared": "fb03a051aee17db7a1954ecf2751c0ccae49b28c7b2027b8f55395f44f305bd5",
    "TableShort": "782dc4fc8777c8cf2b34b10fb153e19cdb3c56225507e71a7b3ac79b8212c4fa",
    "TablePartial": "56670d74d7c7e3e98e6473bc4f584b296d79c08559515fbd90e167f65277c7f1",
    "TableChannel": "914276badd850f275a0e2c2e9357df72b108cd086e4c9368f6dbddacbb7af0ed",
    "TableReadout": "c2c6b999e6eb96c7170321caa360184b5229410de691087278fc2195985f9525",
    "TableArrange": "fef29c56d830f4701b75d76e7b2710bdb675a8f64d13bdf2600c76c4252d9aff",
    "TableOwners": "226eac42e7a775cec6a809a40261ca299aee6d5d9bee13a95e9e16e1b0e4436c",
    "TableCombine": "db51136f26280dcc1516bf657f0fb56d15ce42590cea5b92390faf6586fe71c1",
    "RowPush": "31976404c55ab192e436986d1d83872a5b4a451d0db10150061e9adc15a0579a",
    "RowLedger": "9e0195d0fff2b4a98d16acf1e0ffd27a801f1cc5d70c1ca075bf7612e6f354cb",
}

SOURCE = "OneYTruth/OmegaPTO"
DEST = Path(__file__).resolve().parents[1] / "lean" / "YNext"

def splice(s: str, a: str, b: str, replacement: str = "") -> str:
    left = s.index(a)
    right = s.index(b, left + len(a))
    return s[:left] + replacement + s[right:]

def adapted(name: str, previous: str, s: str) -> str:
    code = s[s.index("namespace OmegaY.PTO"):]
    if name == "TableHeads":
        code = splice(code, "def degree ", "variable {K r n")
    if name == "TableSelf":
        code = splice(code, "  have one :=", "  obtain ⟨a,p,sa⟩", """  obtain ⟨v,ov,sv,eq⟩ := (f.ready nf).site
""")
    if name == "TableStart":
        code = splice(code, "  classical\n  let T", "open Classical in", """  classical
  let T := (F.leaves (S.C x).val).filter (InBand K i)
  obtain ⟨a,h,band⟩ := S.band ir xn
  obtain ⟨v,g,mx⟩ := T.exists_max_image id ⟨a,Finset.mem_filter.mpr ⟨h,band⟩⟩
  obtain ⟨cv,bv⟩ := Finset.mem_filter.mp g
  refine ⟨v,bv,fun d dk => ⟨cv,?_⟩⟩
  intro w cw st
  have bw : InBand K i w :=
    ⟨(st _ dk).symm.trans bv.1,fun t l => (st _ (dk.trans l)).symm.trans (bv.2 t l)⟩
  exact st.symm.coeff_le (mx w (Finset.mem_filter.mpr ⟨cw,bw⟩))

""")
    if name == "TableLanding":
        code = splice(code, " {front : List Nat}", "theorem first_leg",
                      " {F G : Frame}\n  (D : Ledger F r n M)\n\n")
        code = code.replace("#print axioms OmegaY.PTO.Table.Ledger.lands\n", "")
    if name == "TableSeam":
        code = splice(code, "theorem seam {front", "    (pay : Payment",
                      "theorem seam {D : Ledger F r n M}\n")
    if name == "TablePartial":
        code = splice(code, "  {front : List Nat}", "  {D : Ledger", "  {F G : Frame}\n")
        code = code.replace('local notation "G" => Frame.ofMountain step.B\n', "")
    if name == "RowAddress":
        code = splice(code, "variable {F G : Frame}", "structure Readdress",
                      "variable {F G : Frame} {x y z : Fin F.width}\n"
                      "  {a b c : Row} {d e K L : Nat}\n\n")
    if name == "RowLedger":
        code = code[:code.index("open Canonical Expansion")]
        code += ("end Clean\nend OmegaY.PTO.Table.Ledger\n"
                 "#print axioms OmegaY.PTO.Table.Ledger.Clean.push_clean\n")
    if name == "TableChannel":
        code = splice(code, "namespace Payment", "namespace Ledger")
    code = (code.replace("OmegaY.PTO", "YNext.TreeBook")
            .replace("PTO.Path", "YNext.TreeBook.Path")
            .replace("(Frame.ofMountain A)", "F").replace("(Frame.ofMountain step.B)", "G")
            .replace("RowStep v ha", "Junction F G")
            .replace("build_normal_of_success step.run", "step.target")
            .replace("build_normal_of_success ha", "step.source")
            .replace("open Geometry Geometry.Frame Canonical Expansion", "open Geometry Geometry.Frame")
            .replace("open Expansion.Dynamics (Expr)\n", "")
            .replace("open Geometry Geometry.Frame", """open OmegaY
open OmegaY.PTO (Table Word Price old old_lt old_ge old_strict old_cut Stem stem_bump bump_degree bump_coeff_same)
open OmegaY.PTO.Table hiding Ledger Start InBand ticket_complete"""))
    banner = f"""/-
Adapted from {SOURCE}/{name}.lean,
Phyrion1343/WO-PTO-Lean {COMMIT}, Apache-2.0.
See ../LICENSE-WO-PTO-Lean. Generated by ../../y-next/tickets.py.
The geometric arguments use a finite iBLP leaf relation, its fixed-row
initial segments and a cut junction. No mountain execution is assumed.
-/
import YNext.{previous}
"""
    if name == "TableHeads":
        banner += "import OneYTruth.OmegaPTO.TableChannel\n"
    return banner + "\n" + code.strip() + "\n"

def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path, default=DEST)
    args = parser.parse_args()
    outputs = {}
    previous = "TreeJunction"
    for name, pin in PINS.items():
        path = args.checkout / SOURCE / f"{name}.lean"
        raw = path.read_bytes()
        if sha256(raw).hexdigest() != pin:
            raise SystemExit(f"Input hash mismatch for {path}")
        code = adapted(name, previous, raw.decode("utf-8"))
        previous = "Ticket" + name.removeprefix("Table")
        outputs[args.output / f"{previous}.lean"] = code.encode("utf-8")
    for path, raw in outputs.items():
        if args.check:
            if path.read_bytes() != raw:
                raise SystemExit(f"Regeneration mismatch for {path}")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
    print(f"{len(outputs)} ticket modules " + ("verified" if args.check else "generated"))

if __name__ == "__main__":
    main()
