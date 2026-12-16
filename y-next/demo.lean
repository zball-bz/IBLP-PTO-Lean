import YNext.Complement

/-! Optional demo. Run with the same LEAN_PATH as the proof files. -/
open IBLP IBLP.Shift IBLP.WF030 OneY OneY.PairPTO
open YNext.Book

def showWord (s : OneY.Numeric.GeneratedExpr) : IO Unit := do
  let y := encode s
  let t := decode y
  let p := t.val.values
  unless p = s.val.values do throw <| IO.userError "round-trip failure"
  IO.println s!"{s.val.values} → {y.val.length} 行 → {p}"

def demoStage (d h : ℕ) : Below :=
  ⟨stageAt d h,(fromD (stage_valid d h)).1,
    (raw_lt (stage_valid d h) Path.belowB).mp
      ((stage_strict d h).trans (YNext.Tower.strict_block d))⟩

def showStage (d h : ℕ) : IO Unit := do
  let x := demoStage d h
  let s := decode x
  let image := inImage x
  if image then throw <| IO.userError "expected an omitted diagram"
  IO.println s!"P_{d+1}[{d+2*h+6}]（{x.val.length} 行）向上取整到 {s.val.values}，在像中 = {image}"

def main : IO Unit := do
  showWord (YCompare.child YCompare.Flat.root 4)
  showWord YCompare.Flat.root
  showWord (raised YCompare.Flat.root)
  showWord (powerAt 0 3)
  showWord (seedWord 2)
  showWord (powerAt 1 2)
  showWord (seedWord 3)
  showWord (seedWord 4)
  showStage 0 2
  showStage 1 1
