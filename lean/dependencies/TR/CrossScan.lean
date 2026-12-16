import TR.CrossDry

/-! A crossing creates one actual staircase followed by an unaltered
translated B part. Both the frozen star journal and the eventual scan
of all blocks of a single operation are accounted for here. -/
namespace IBLP.Shift.TR.Cross
open WF030

def opening (V : Diagram) (a : ℕ) := gap V (quad 0 1 a (V.length+1))
def rise (V : Diagram) (a : ℕ) := (opening V a).length
def front (V : Diagram) (a : ℕ) :=
  V ++ family (V.length+1) (quad 0 1 a (V.length+1)) (opening V a)
def extend (T V : Diagram) (a : ℕ) := front V a ++ band T a (V.length+1) (rise V a)
def destination (V : Diagram) (a e : ℕ) := V.length+1+rise V a+e
def crossed (T : Diagram) (e : ℕ) : Diagram → ℕ → ℕ → Diagram
  | V, _, 0 => V
  | V, a, n+1 => crossed T e (extend T V a) (destination V a e) n

variable {T V : Diagram} {a b c e x : ℕ} {bk : Book}

theorem front_len (V : Diagram) (a : ℕ) : (front V a).length=V.length+1+rise V a := by
  rw [front,List.length_append,fam_len,rise];omega

theorem extend_len (T V : Diagram) (a : ℕ) :
    (extend T V a).length=V.length+1+rise V a+T.length := by
  rw [extend,List.length_append,front_len,band_len]

theorem raise_map (_l : 1<b) (d : ℕ) (f g : ℕ → ℕ)
    (h : ∀ z, (if b<f z then f z+d else f z) = g z) :
    raiseAfter b d ∘ pushLine f = pushLine g := by
  have q : (fun v => if b<v then v+d else v) ∘ f = g := funext h
  funext r
  simp only [Function.comp_apply,raiseAfter,pushLine,List.map_map,q]

theorem tail_raise (T : Diagram) (l : 1<a) (h : a<b) (d : ℕ) :
    (band T a b 0).map (raiseAfter b d) = band T a b d := by
  rw [band,band,List.map_map,raise_map (by omega) d _ (port a b d)]
  intro z
  unfold port
  split_ifs <;> omega

theorem later_raise (T : Diagram) (l : 1<c) (h : c<a) (p : a<b) (d : ℕ) :
    (rawGroup T a b).map (raiseAfter c d)=rawGroup T (a+d) (b+d) := by
  rw [rawGroup,rawGroup,List.map_cons,band,band,List.map_map,
    raise_map l d _ (port (a+d) (b+d) 0) (by
      intro z; unfold port; split_ifs <;> omega)]
  congr 1
  simp only [quad,raiseAfter,List.map_cons,List.map_nil,if_neg (show ¬c<0 by omega),
    if_neg (show ¬c<1 by omega),if_pos h,if_pos (h.trans p)]

theorem bare_raise (T : Diagram) (l : 1<c) (h : c<a) (p : a<b) (d n e : ℕ)
    (w : e≤T.length) :
    (bare T e a b n).map (raiseAfter c d)=bare T e (a+d) (b+d) n := by
  induction n generalizing a b with
  | zero => simp [bare]
  | succ n ih =>
    rw [bare,bare,List.map_append,later_raise T l h p d,ih (by omega) (by omega),
      show b+e+d=b+d+e by omega,show b+(T.length+1)+d=b+d+(T.length+1) by omega]

theorem remainder_row (l : 1<a) (h : a<b) (w : e≤T.length) (pos : 0<e)
    (Q : List ℕ) (n : ℕ) :
    remainder b Q (band T a b 0++bare T e (b+e) (b+(T.length+1)) n) =
      band T a b Q.length ++ bare T e (b+Q.length+e) (b+Q.length+(T.length+1)) n := by
  unfold remainder
  cases Q with
  | nil => rfl
  | cons r Q =>
    rw [if_neg (by simp),List.map_append,tail_raise T l h,
      bare_raise T (by omega) (by omega) (by omega) _ _ _ w,
      show b+e+(r::Q).length=b+(r::Q).length+e by omega,
      show b+(T.length+1)+(r::Q).length=b+(r::Q).length+(T.length+1) by omega]

theorem scan_law (s : Skeleton T) (l : 1<a) (h : a<V.length+1)
    (u : bk.length=V.length) (w : e≤T.length) (pos : 0<e) (n : ℕ) :
    scan (bare T e a (V.length+1) n).length V bk (bare T e a (V.length+1) n)
      = crossed T e V a n := by
  induction n generalizing V bk a with
  | zero => simp [bare,scan,crossed]
  | succ n ih =>
    let b := V.length+1
    let q := opening V a
    let Y := bare T e (b+e) (b+(T.length+1)) n
    let Z := bare T e (b+q.length+e) (b+q.length+(T.length+1)) n
    have nL : Y.length=Z.length := by unfold Y Z;rw [bare_len,bare_len]
    let book := bk++(q::List.replicate q.length [])
    have h1 : (front V a).length=b+q.length := front_len V a
    have eq : book.length=(front V a).length := by
      rw [h1];simp [book,u,b];omega
    obtain ⟨news,v,tailEq⟩ := scan_band l h h1 s (fresh bk (by omega) q) Z
    have newlen : news.length=(extend T V a).length := by
      rw [v,eq,extend,List.length_append,band_len]
    have dest1 : 1<destination V a e := by unfold destination;omega
    have dest2 : destination V a e < (extend T V a).length+1 := by
      rw [extend_len];unfold destination;omega
    have zEq : Z=bare T e (destination V a e) ((extend T V a).length+1) n := by
      rw [extend_len];unfold Z b destination rise q
      rw [Nat.add_assoc _ T.length 1]
    have nextEq := ih dest1 dest2 newlen
    rw [←zEq] at nextEq
    rw [bare,rawGroup,List.cons_append,List.length_cons,step_scan,
      show markCompletion V bk (quad 0 1 a (V.length+1))=quad 0 1 a (V.length+1) by rfl,
      remainder_row l h w pos,List.length_append,band_len,crossed]
    change scan (T.length+Y.length) (front V a) book (band T a b q.length++Z)=_
    rw [nL,tailEq]
    exact nextEq

#print axioms scan_law
end IBLP.Shift.TR.Cross
