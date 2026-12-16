import YNext.GrowWeb

/-! The complete initial display and its exact location between two
genuine physical cuts. The separation survives every nonempty greedy
descent inside that display. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

open IBLP.Shift.AtBlock
open YNext.Tower
variable {f g : Sizes} {a : ℕ} {Z : Diagram}

variable {P Q : Panel}

def powerAt (d h : ℕ) := powerWord (d+1) h

theorem powerAt_size (d h : ℕ) : size (powerAt d h)=h+1 :=
  power_length _ _

namespace Web
variable (w : Web d h d)

def panel : Panel where
  term := powerAt d h
  diagram := expand w.rows h
  depth := d
  cap := h
  col := Init.col w.rows w.right d h
  valid := w.ready.valid.trans w.ready.reach
  shallow := power_shallow _ _
  good := by
    change Good (Tower.native (power (d+1) h)) d h (power (d+1) h).values.length
    rw [power_length]
    apply Good.raw
    intro j q
    have l := Nat.le_of_lt_succ q
    exact (Init.Ready.height (d:=d) le_rfl l).le.trans l
  draw := by
    change Full _ _ _ _ _ (power (d+1) h).values.length
    rw [power_length]
    exact w.ready.full

theorem root : Path (stageAt d h) w.panel.out :=
  w.path.trans (w.ready.reach.trans (Path.ofPrefix w.panel.pre))

theorem first : fence d h <+: w.panel.part 0 ∧
    (fence d h).length<(w.panel.part 0).length := by
  have z : 0<size w.panel.term := by change 0<size (powerAt d h);rw [powerAt_size];omega
  have g := w.gap
  have b : w.right 0≤w.rows.length :=
    (w.ready.route.le (Nat.zero_le _) le_rfl).trans w.ready.stop.le
  have u : fence d h <+: w.rows.dropLast := by
    rw [List.dropLast_eq_take];exact List.prefix_take_iff.mpr ⟨w.has,by omega⟩
  have o : fence d h <+: w.panel.diagram := u.trans (scanPrior ..)
  have v : (fence d h).length<w.panel.finish 0 := by
    have p : w.panel.col 0 0≤w.panel.finish 0 := (w.panel.draw.col z).le (Nat.zero_le _) le_rfl
    change Init.col w.rows w.right d h 0 0≤_ at p
    rw [Init.Ready.mark_zero] at p
    exact g.trans_le p
  exact ⟨List.prefix_take_iff.mpr ⟨o,v.le⟩,by rw [w.panel.part_length z];exact v⟩

end Web

def initial (d h : ℕ) : Panel := (Web.atBand d h d le_rfl).panel

theorem initial_word (d h : ℕ) : (initial d h).term=powerAt d h := rfl

theorem stage_valid (d h : ℕ) : Path D (stageAt d h) :=
  (Bands.std d).next _ ((sound030.ofPath (Bands.std d)).always _)

theorem stage_bound (d h : ℕ) :
    Shift.R (initial d h).out ≤ Shift.R (stageAt d h) :=
  path_le (sound030.ofPath (stage_valid d h)) (Web.root _)

theorem first_bound (u : Route (initial d h) s Q) (v : 0<size s) :
    fence d h <+: Q.out ∧ (fence d h).length<Q.out.length := by
  have p := (u.first v).2
  have t : 0<size Q.term := by rw [u.term];exact v
  have g := Q.part_pre t
  have e : fence d h <+: (initial d h).part 0 ∧
      (fence d h).length<((initial d h).part 0).length := Web.first _
  rw [p] at e
  exact ⟨e.1.trans g,e.2.trans_le g.length_le⟩

theorem crosses (u : Route (initial d h) s Q) (v : 0<size s) :
    Shift.R (fence d h)<Shift.R Q.out :=
  prefix_lt Q.sound (first_bound u v).1 (first_bound u v).2

#print axioms initial
#print axioms crosses
end YNext.Book
