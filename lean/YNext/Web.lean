import YNext.Ceiling

/-! The initial allocation reserves a separating physical prefix
for every power, including powers of the first alphabet (01). -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

open IBLP.Shift.AtBlock
open YNext.Tower
variable {f g : Sizes} {a : ℕ} {Z : Diagram}


def fence (d h : ℕ) := op (Bands.X d) (d+2*h+4)
def stageAt (d h : ℕ) := op (Bands.X d) (d+2*h+6)

theorem next_fence (d h : ℕ) : fence d (h+1)=stageAt d h := by
  rw [stageAt,fence,show d+2*(h+1)+4=d+2*h+6 by omega]

structure Web (d h a : ℕ) where
  rows : Diagram
  left : Sizes
  right : Sizes
  ready : Init.Ready rows left right d h a
  path : Path (stageAt d h) rows
  has : fence d h <+: rows
  gap : (fence d h).length<right 0

namespace Web

theorem small : Launch four id (fun i => 2+i) 0 := by
  refine ⟨⟨Stair.four_path,rfl,⟨by decide,by decide,rfl⟩⟩,⟨?_⟩,⟨?_⟩,rfl,rfl,?_,?_⟩
  · intro i u
    change i<2 at u
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> exact ⟨by decide,by decide,rfl⟩
  · intro i u
    change i<1 at u
    rw [show i=0 by omega]
    exact ⟨by decide,by decide,rfl⟩
  · intro i z u
    change i<2 at u
    rw [show i=1 by omega]
    refine ⟨by decide,rfl,rfl,rfl,?_⟩
    intro j l;rw [show j=0 by omega]
    exact ⟨0,by decide,rfl,rfl,rfl⟩
  intro j l;omega

theorem entrance (w : Launch X f g d) (m : ℕ) :
    Launch.rightAt X g d (m+2) 0=(op X (m+2)).length+1 := by
  rw [Launch.on_left (by have:=Launch.count d;omega : 0<span d),←w.joint,w.main.before,
      ←w.main.pivot,expand_op w.main.positive]
  exact (w.stage (m+1)).main_φ

def base (w : Launch (Bands.X d) f g d) (h : ℕ) : Web d h 0 where
  rows := stageAt d h
  left := Launch.left (Bands.X d) f g d
  right := Launch.rightAt (Bands.X d) g d (d+2*h+4)
  ready := by
    have e := w.wide (d+2*h+4)
    rw [show span d+(d+2*h+4)=Init.reserve d h 0 by unfold span Init.reserve;omega] at e
    exact Init.initial e
  path := .here _
  has := (sound030.ofPath (Bands.std d)).nested (by omega)
  gap := by rw [entrance w (d+2*h+2)];exact Nat.lt_succ_self _

def start (d h : ℕ) : Web d h 0 :=
  match d with
  | 0 => base (by rw [Bands.X0]; exact small : Launch (Bands.X 0) id (fun i=>2+i) 0) h
  | k+1 => base (by rw [←numbered (Nat.succ_pos k)];exact Origin.launch k :
      Launch (Bands.X (k+1)) (Origin.left k) (Origin.right k) (k+1)) h
end Web

#print axioms Web.start
end YNext.Book
