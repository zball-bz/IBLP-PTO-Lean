import YNext.Panels
import YNext.FastWords

attribute [local csimp] YNext.Fast.root_eq YNext.Fast.child_eq

/-! One deterministic grid for the infinite copy template. Earlier
completed columns have identical physical prefixes at every larger
block count, including when completion added nonempty families. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

open YNext.Tower
variable {F : Grid} {p : Deal} {P Q : Panel}

theorem take_same (u : X <+: Y) (le : j≤X.length) :
    X.take j=Y.take j := by
  have e := congrArg (List.take j) (List.prefix_iff_eq_take.mp u)
  rwa [List.take_take,min_eq_left le] at e

theorem Panel.shown (P : Panel) :
    Full P.out (Tower.native P.term.val) P.col P.depth P.cap (size P.term) :=
  P.draw.crop P.good P.pre le_rfl (fun _ _ => le_rfl) (fun _ l => P.limit l)

theorem Panel.cut_part (u : X <+: P.diagram) (le : P.finish j≤X.length) :
    X.take (P.finish j)=P.part j := take_same u le

structure Family (P : Panel) where
  run : ℕ→Panel
  term : ∀ n, (run n).term=child P.term n
  strict : ∀ n, Descent (run n).out P.out
  ordered : ∀ {i j}, i≤j → (run i).Extends (run j)
  oldPart : ∀ n, ∀ j, j<size P.term-1 → (run n).part j=P.part j

namespace Panels
def table (p : Deal) (X : Diagram) (F : Grid) : ℕ→Grid
  | 0 => F
  | n+1 => p.grid X n F (table p X F n)

theorem strip (a : p.Input X F) (m : ℕ) : p.Strip X F (table p X F m) m := by
  induction m with
  | zero => exact a.initial
  | succ m ih =>
    rw [table]
    exact Deal.Pass.next (b:=m) ⟨a,ih⟩

theorem stable (q : j<p.edge m) (l : m≤n) : table p X F n j=table p X F m j := by
  induction l with
  | refl => rfl
  | @step n l ih =>
    have h : p.edge m≤p.edge n := (strictMono_nat_of_lt_succ p.progress).monotone l
    rw [table,Deal.Pass.kept (q.trans_le h),ih]

structure Start (p : Deal) (P : Panel) (X : Diagram) : Prop where
  data : p.Input X P.col
  term : p.word=P.term.val
  depth : p.depth=P.depth
  cap : p.cap=P.cap
  sub : X <+: P.out

namespace Start
variable (a : Start p P X)
include a

theorem last : p.last=size P.term-1 := by rw [Deal.last,a.term]
theorem len (n : ℕ) : size (child P.term n)=p.edge n := by
  rw [←p.edge_len,a.term];rfl

theorem full (n : ℕ) :
    Full (expand X n) (Tower.native (child P.term n).val)
      (table p X P.col n) p.depth p.cap (size (child P.term n)) := by
  have u := (p.coincide n).draw (strip a.data n).finish
  rw [a.len]
  rw [a.term] at u
  exact u

theorem valid (n : ℕ) : Path D (expand X n) := by
  have e := fs_path (sound030.ofPath a.data.valid) n
  rw [fs,if_neg a.data.positive.ne'] at e
  exact a.data.valid.trans e

def showAt (n : ℕ) : Panel where
  term := child P.term n
  diagram := expand X n
  depth := p.depth
  cap := p.cap
  col := table p X P.col n
  valid := a.valid n
  shallow := by rw [a.depth];exact Shallow.expand P.shallow _
  good := by
    rw [a.len]
    have u := (p.coincide n).law (p.next_good _)
    rw [a.term] at u
    exact u
  draw := a.full n

theorem drop (n : ℕ) : Descent (a.showAt n).out P.out := by
  have h := P.valid.trans (Path.ofPrefix P.pre)
  have g := a.data.positive
  have z := Chart.control_descent h a.sub
    (List.ne_nil_of_length_pos (a.data.stage 0).ne) n
  rw [fs,if_neg g.ne'] at z
  have e := (a.showAt n).pre
  rcases pathCases (Path.ofPrefix e) with eq|l
  · exact (show expand X n=_ from eq) ▸ z
  exact l.trans z

theorem finish (l : j<p.edge n) :
    (a.showAt n).finish j=table p X P.col n j (tip (p.dstShape j) (p.depth+1)) := by
  have v := (p.coincide n).at_col (d:=p.depth) (h:=p.cap) l
  rw [a.term] at v
  change table p X P.col n j (tip (shape (Tower.native (Numeric.expand P.term.val n)) p.depth p.cap j) (p.depth+1))=_
  rw [←v]

theorem ordered (l : m≤n) : (a.showAt m).Extends (a.showAt n) := by
  have v := a.data.stage 0
  refine ⟨nested _ l,?_⟩
  intro j q
  change j<size (child P.term m) at q
  rw [a.len] at q
  have g := q.trans_le ((strictMono_nat_of_lt_succ p.progress).monotone l)
  have q' : j<size (a.showAt m).term := by rw [←a.len] at q;exact q
  have e : (a.showAt m).finish j=(a.showAt n).finish j := by
    rw [a.finish q,a.finish g,stable q l]
  rw [Panel.part,Panel.part,←e]
  exact take_same (v.ready.more v.ctrl l) ((a.showAt m).lim q')

theorem prior (n : ℕ) (l : j<size P.term-1) :
    (a.showAt n).part j=P.part j := by
  have e : j<p.last := by rw [a.last];exact l
  have z : j<p.edge 0 := by rw [p.edge_0];exact e
  have u := z.trans_le ((strictMono_nat_of_lt_succ p.progress).monotone (Nat.zero_le n))
  have w : P.finish j=P.col j (p.limit j) := by
    rw [p.cut_old e]
    change _=P.col j (tip (shape (Tower.native p.word) p.depth p.cap j) _)
    rw [a.term,a.depth,a.cap];rfl
  have k : (a.showAt n).finish j=P.finish j := by
    rw [a.finish u,stable z (Nat.zero_le n),table,p.unchanged e,w,p.cut_old e]
  have b : P.finish j≤X.dropLast.length := by
    rw [w,List.length_dropLast]
    have g := a.data.live e.le (i:=p.limit j) le_rfl
    omega
  have o : X.dropLast <+: expand X n := scanPrior ..
  rw [Panel.part,k]
  exact (take_same o b).symm.trans (Panel.cut_part
    ((List.dropLast_prefix _).trans (a.sub.trans P.pre)) b)

def family : Family P :=
  ⟨a.showAt,fun _ => rfl,a.drop,fun l => a.ordered l,fun n _ h => a.prior n h⟩

end Start
end Panels
end YNext.Book
