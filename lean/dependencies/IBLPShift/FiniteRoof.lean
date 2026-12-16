import IBLPShift.BandStart
import IBLPShift.TopWidth

/-! The active row after the next positive expansion is a genuine
medium row. Its two halves have the exact size 2s+t+1. -/
namespace IBLP.Shift.Bands
open WF030
variable {n : Nat}

def tip (n : Nat) := b n+(T n).length
def topRow (n : Nat) := line (X (n+1)) (tip n)

theorem tip_len (n : Nat) : (floor n).length=tip n := by
  rw [floor,List.length_append,fam_len]
  unfold tip b a;omega

theorem terminal (n : Nat) : tip n+1=(X (n+1)).length := by
  rw [step,List.length_append,tip_len,List.length_singleton]

theorem top_read (n : Nat) :
    topRow n = native (b n) (quad 0 1 (a n) (b n)) (T n) (T n).length := by
  rw [topRow,step,lineInitial (List.prefix_append _ _) (tip_len n).ge
    (by unfold tip b;omega)]
  exact body _ _ (Nat.le_refl _)

theorem structure_at (n : Nat) :
    (topRow n).count=(topRow n).period ∧ (topRow n).count=2*(n+2) ∧
    (topRow n).center=a n ∧ Qedge (X (n+1)) (topRow n).pivot (a n) := by
  have h := family_data n
  have e := (road n).each (Nat.le_refl _)
  rw [pathEnd] at e
  rw [top_read]
  refine ⟨h.mid rfl,?_,h.topCenter,?_⟩
  · rw [h.count (Nat.le_refl _),T_len,show (quad 0 1 (a n) (b n)).count=2 by rfl];omega
  rw [h.pivotAt (Nat.le_refl _)]
  exact e.lift (earlier n)

theorem top_cells (n x y z : Nat) (w : Cell (topRow n) x y z) : Qedge (X (n+1)) x y := by
  rw [top_read] at w
  rcases ((family_data n).cells (Nat.le_refl _)).mp w with h | ⟨i,l,rfl,rfl,_⟩
  · obtain ⟨i,f,rfl,rfl,_⟩ := h
    change i+1<2 at f
    rw [show i=0 by omega]
    exact Qedge.lift (X:=four) (a:=0) (b:=1) ⟨by decide,by decide,rfl⟩ (anchor _)
  exact ((road n).each (Nat.le_of_lt l)).lift (earlier n)

theorem terminal_size (n t : Nat) :
    let r := active (op (X (n+1)) (t+2))
    r.count=r.period ∧ r.count=2*(n+2)+(t+1) := by
  have run := blue n
  rw [expand_op run.positive]
  let k : Block := ⟨X (n+1),t⟩
  have h : AtBlock k := run.atBlock t
  have e : k.P=b n := run.pivot
  have v : k.A=a n := by change (active (X (n+1))).minPt=a n;rw [run.row];rfl
  have sz : tip n+1=k.X.length := terminal _
  have low : k.P≤tip n := by rw [e,tip];omega
  obtain ⟨mid,w,cent,edge⟩ := structure_at n
  have high : 1<(topRow n).period := by omega
  have p := h.complex low (by omega) high
  have l : (k.row (tip n)).pivot<k.A := by rw [v];exact edge.lt
  have m := h.last_size p sz mid l (top_cells n)
  have pad : (k.pad (tip n)).length=t+1 := by
    rw [h.pad_eq low (by omega),if_neg (show (k.row (tip n)).period≠1 from Nat.ne_of_gt high),
      h.old _ l,show (k.row (tip n)).center=a n from cent]
    have u : k.φ (a n)=site (X (n+1)) t (b n) := run.before t
    rw [u]
    exact run.central edge t
  exact ⟨m.1,m.2.trans (congrArg₂ Nat.add w pad)⟩

theorem roof (s m : Nat) (h : 2≤s) (l : 2≤m) :
    let r := active (op (op IBLP.B s) m)
    r.count=r.period ∧ r.count=2*s+(m-1) := by
  obtain ⟨n,rfl⟩ : ∃ n, s=n+2 := ⟨s-2,by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t, m=t+2 := ⟨m-2,by omega⟩
  rw [expand_op (X:=IBLP.B) (by decide)]
  exact terminal_size n t

theorem budget (s N : Nat) (h : 2≤s) :
    let r := active (op (op IBLP.B s) (2*N+3))
    r.count=r.period ∧ r.count=2*s+2*N+2 := by
  have g := roof s (2*N+3) h (by omega)
  exact ⟨g.1,g.2.trans (by omega)⟩

#print axioms structure_at
#print axioms roof
#print axioms budget
end IBLP.Shift.Bands
