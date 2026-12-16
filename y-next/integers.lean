import YNext.ExactRead

/-! Executable rank-preserving translation on the indicated family. -/
open YNext.Book.Fixed

def checkWord (s : OneY.Numeric.GeneratedExpr) : IO Unit := do
  let some X := readWord s | throw (IO.userError "expected a matched seed suffix")
  let some t := readDiagram X | throw (IO.userError "missing inverse")
  unless t.val.values=s.val.values do throw (IO.userError "incorrect inverse")
  IO.println s!"{s.val.values} → {X.length} 行 → {t.val.values}"

def main : IO Unit := do
  for d in [:4] do
    checkWord (word d 0)
    checkWord (word d 3)
  unless (readWord YCompare.Flat.root).isNone do throw (IO.userError "unexpected low word")
  unless (readDiagram IBLP.B).isNone do throw (IO.userError "unexpected endpoint")

