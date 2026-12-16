import IBLPShift.BareTiles

/-! In a completed wide block the three-point row reads the bottom
of the family, and the added d siblings all have that three-point row
as father. The q-interval for the next block has gained exactly two
points. A narrow block adds just one. -/
namespace IBLP.Shift.Tiles
open WF030

variable {X Y : Diagram} {a b z n m k : Nat} {T : List Nat}

theorem raise_twigs (p : a≤b) (q : b<z) (d n : Nat) :
    (twigs a b z d).map (raiseAfter b n)=twigs a b (z+n) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [twigs,twigs,List.map_append,ih]
    simp only [List.map_cons,List.map_nil,raiseAfter,quad,if_neg (Nat.not_lt.mpr p),
      if_neg (Nat.lt_irrefl b),if_pos q,if_pos (show b<z+1+d by omega)]
    rw [show z+1+d+n=z+n+1+d by omega]

theorem dry_step (X Y : Diagram) (bk : Book) (r : Line) (m : Nat)
    (u : r.marks=[]) (f : gap X r=[]) :
    scan (m+1) X bk (r::Y) = scan m (X++[r]) (bk++[[]]) Y := by
  have z : markCompletion X bk r=r := by rw [markCompletion,if_pos (by simp [u])]
  rw [scan,z,f];rfl

theorem dry_twigs (p : Qedge X b z) (a d : Nat) (Y : Diagram) (bk : Book) :
    ∃ bk', scan (Y.length+d) X bk (twigs a b z d++Y) =
      scan Y.length (X++twigs a b z d) bk' Y := by
  induction d generalizing Y bk with
  | zero => exact ⟨bk,by simp [twigs]⟩
  | succ d ih =>
    rw [twigs,List.append_assoc,List.singleton_append]
    obtain ⟨bk',e⟩ := ih (quad a b z (z+1+d)::Y) bk
    rw [List.length_cons] at e
    have g : gap (X++twigs a b z d) (quad a b z (z+1+d))=[] := by
      apply noGap
      change (line _ z).father≤b
      rw [(p.lift (List.prefix_append _ _)).father]
      exact Nat.le_refl _
    exact ⟨bk'++[[]],by
      rw [show Y.length+(d+1)=Y.length+1+d by omega,e,dry_step _ _ _ _ _ rfl g,
        List.append_assoc]⟩

namespace Mode
variable {w : Mode}

def bend (b l : Nat) : Mode → Nat
  | .narrow _ => b
  | .wide _ => b+1+l

def extra (a b : Nat) : Mode → List Nat
  | .narrow _ => [a]
  | .wide _ => [a,b]

def speed : Mode → Nat
  | .narrow _ => 1
  | .wide _ => 2

def done (w : Mode) (a b : Nat) (T : List Nat) :=
  family b (w.row a b) T ++ w.more a b (b+1+T.length)

def fitted (w : Mode) (a b : Nat) (T : List Nat) : Nat → Diagram
  | 0 => []
  | k+1 => w.done a b T ++ w.fitted (w.bend b T.length) (b+w.width+T.length)
    (T++w.extra a b) k

theorem done_len (w : Mode) (a b : Nat) (T : List Nat) :
    (w.done a b T).length=w.width+T.length := by
  cases w <;> simp [done,more,width,fam_len,twigs_len] <;> omega

theorem extra_len (w : Mode) (a b : Nat) : (w.extra a b).length=w.speed := by
  cases w <;> rfl

theorem raise_more (w : Mode) (p : a≤b) (n : Nat) :
    (w.more a b (b+1)).map (raiseAfter b n)=w.more a b (b+1+n) := by
  cases w with
  | narrow => rfl
  | wide d =>
    rw [more,more,List.map_cons,raise_twigs p (by omega)]
    simp only [three,raiseAfter,List.map_cons,List.map_nil,if_neg (Nat.not_lt.mpr p),
      if_neg (Nat.lt_irrefl b),if_pos (show b<b+1 by omega)]

theorem raise_high_twigs (e : n<a) (p : n<b) (q : n<z) (d k : Nat) :
    (twigs a b z d).map (raiseAfter n k) = twigs (a+k) (b+k) (z+k) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [twigs,twigs,List.map_append,ih]
    simp only [List.map_cons,List.map_nil,raiseAfter,quad,if_pos e,if_pos p,if_pos q,
       if_pos (show n<z+1+d by omega)]
    rw [show z+1+d+k=z+k+1+d by omega]

theorem raise_tile (e : w.start+1≤n) (p : n<a) (q : a<b) (k : Nat) :
    (w.tile a b).map (raiseAfter n k) = w.tile (a+k) (b+k) := by
  rw [tile,List.map_cons,tile]
  congr 1
  · simp only [row,quad,raiseAfter,List.map_cons,List.map_nil,
      if_neg (show ¬n<w.start by omega),if_neg (Nat.not_lt.mpr e),if_pos p,if_pos (show n<b by omega)]
  cases w with
  | narrow => rfl
  | wide d =>
    rw [more,more,List.map_cons,raise_high_twigs p (by omega) (by omega)]
    simp only [three,raiseAfter,List.map_cons,List.map_nil,if_pos p,if_pos (show n<b by omega),
      if_pos (show n<b+1 by omega)]
    rw [show b+1+k=b+k+1 by omega]

theorem middle_ge (w : Mode) (b : Nat) : b≤w.middle b := by cases w <;> simp [middle]
theorem bend_ge (w : Mode) (b l : Nat) : b≤w.bend b l := by cases w <;> simp [bend];omega

theorem raise_raw (e : w.start+1≤n) (p : n<a) (q : a<b) (k t : Nat) :
    (w.raw a b t).map (raiseAfter n k) = w.raw (a+k) (b+k) t := by
  induction t generalizing a b with
  | zero => rfl
  | succ t ih =>
    have l : n<w.middle b := by have:=w.middle_ge b;omega
    have r : w.middle (b+k)=w.middle b+k := by cases w <;> simp [middle] <;> omega
    rw [raw,raw,List.map_append,raise_tile e p q,ih l (w.middle_lt b),r,
      show b+w.width+k=b+k+w.width by omega]

theorem raise_tail (p : w.start+1<a) (q : a<b) (k t : Nat) :
    (w.raw (w.middle b) (b+w.width) t).map (raiseAfter b k) =
      w.raw (w.bend b k) (b+w.width+k) t := by
  cases w with
  | wide d =>
    exact raise_raw (w:=wide d) (a:=b+1) (by omega) (by omega) ((wide d).middle_lt b) k t
  | narrow c =>
    change (raw (narrow c) b (b+1) t).map _=raw (narrow c) b (b+1+k) t
    change c+1<a at p
    cases t with
    | zero => rfl
    | succ t =>
      have h := raise_raw (w:=narrow c) (a:=b+1) (n:=b) (by change c+1≤b;omega) (by omega)
        ((narrow c).middle_lt (b+1)) k t
      simp only [width] at h
      rw [raw,raw,List.map_append]
      simp only [middle,width,h]
      rw [show b+1+1+k=b+1+k+1 by omega]
      simp only [tile,row,start,more,quad,List.cons_append,List.nil_append,
        List.map_cons,List.map_nil,raiseAfter,if_neg (show ¬b<c by omega),
        if_neg (show ¬b<c+1 by omega),if_neg (Nat.lt_irrefl b), if_pos (show b<b+1 by omega)]


theorem more_dry (w : Mode) (a b : Nat) (e : X.length+1=z) (l : b<z)
    (bk : Book) (Y : Diagram) :
    ∃ bk', scan ((w.more a b z).length+Y.length) X bk (w.more a b z++Y) =
      scan Y.length (X++w.more a b z) bk' Y := by
  cases w with
  | narrow => exact ⟨bk,by simp [more]⟩
  | wide d =>
    have p := Qedge.single X (three a b z) e l rfl
    obtain ⟨v,h⟩ := dry_twigs p a d Y (bk++[[]])
    refine ⟨v,?_⟩
    rw [more,List.length_cons,twigs_len,List.cons_append,
      show d+1+Y.length=Y.length+d+1 by omega,dry_step _ _ _ _ _ rfl (by simp [gap]),h,
      List.append_assoc,List.singleton_append]

theorem fit_road (d : Road X (w.start+1) T a) (e : X.length+1=b) :
    Road (X++w.done a b T) (w.start+1) (T++w.extra a b) (w.bend b T.length) := by
  have lt := d.ends.2
  have p : Qedge (X++family b (w.row a b) T) a b := d.entry (by omega) e
  have f := (d.lift (List.prefix_append _ _)).more p
  rw [done,←List.append_assoc]
  cases w with
  | narrow c => rw [more,List.append_nil];exact f
  | wide u =>
    let Y := X++family b ((wide u).row a b) T
    have l : Y.length+1=b+1+T.length := by
      unfold Y
      rw [List.length_append,fam_len];omega
    have g := Qedge.single Y (three a b (b+1+T.length)) l (a:=b) (by omega) rfl
    have h := (f.lift (List.prefix_append _ _)).more g
    rw [List.append_assoc T] at h
    rw [more,←List.singleton_append,←List.append_assoc]
    exact h.lift (List.prefix_append _ _)

theorem raw_scan_step (d : Road X (w.start+1) T a) (e : X.length+1=b)
    (bk : Book) (t : Nat) :
    let nxt := w.raw (w.bend b T.length) (b+w.width+T.length) t
    ∃ bk', scan (w.raw a b (t+1)).length X bk (w.raw a b (t+1)) =
      scan nxt.length (X++w.done a b T) bk' nxt := by
  dsimp only
  have p := d.ends.1
  have q : a<b := by have:=d.ends.2;omega
  let Y := w.raw (w.middle b) (b+w.width) t
  let Z := w.raw (w.bend b T.length) (b+w.width+T.length) t
  have m : markCompletion X bk (w.row a b)=w.row a b := rfl
  have g : gap X (w.row a b)=T := d.gap_eq w.start b
  have h : (if T.isEmpty then w.more a b (b+1)++Y
    else (w.more a b (b+1)++Y).map (raiseAfter b T.length)) =
    w.more a b (b+1+T.length)++Z := by
    have u := raise_tail p q T.length t
    have v := w.raise_more (Nat.le_of_lt q) T.length
    unfold Y Z
    split
    · rename_i z
      rw [List.isEmpty_iff.mp z,List.length_nil] at u v ⊢
      have a0 : raiseAfter b 0=id := by
        funext r
        cases r
        simp [raiseAfter]
      rw [a0,List.map_id] at u
      rw [Nat.add_zero, u]
    rw [List.map_append,v,u]
  have l : (X++family b (w.row a b) T).length+1=b+1+T.length := by
    rw [List.length_append,fam_len];omega
  obtain ⟨v,u⟩ := w.more_dry a b l (by omega) (bk++(T::List.replicate T.length [])) Z
  refine ⟨v,?_⟩
  rw [raw,tile,List.cons_append,List.length_cons,scan,m,g,e,h]
  have lt : (w.more a b (b+1)++Y).length=(w.more a b (b+1+T.length)).length+Z.length := by
    unfold Y Z
    rw [List.length_append,raw_len,raw_len]
    cases w <;> simp [more,twigs_len]
  rw [lt,u,done,List.append_assoc]

theorem fit_scan (d : Road X (w.start+1) T a) (e : X.length+1=b)
    (bk : Book) (t : Nat) :
    scan (w.raw a b t).length X bk (w.raw a b t) = X++w.fitted a b T t := by
  induction t generalizing a b X T bk with
  | zero => simp [fitted,raw,scan]
  | succ t ih =>
    obtain ⟨v,u⟩ := raw_scan_step d e bk t
    rw [u,ih (fit_road d e) (by rw [List.length_append,done_len];omega),fitted,
      List.append_assoc]

theorem fitted_len (w : Mode) (a b : Nat) (T : List Nat) (t : Nat) :
    2*(w.fitted a b T t).length=2*t*(w.width+T.length)+w.speed*t*(t-1) := by
  suffices h : 2*(w.fitted a b T t).length+w.speed*t=2*t*(w.width+T.length)+w.speed*t*t by
    cases t with
    | zero => simp [fitted]
    | succ t => rw [Nat.succ_sub_one];rw [Nat.mul_succ (w.speed*(t+1)) t] at h;omega
  induction t generalizing a b T with
  | zero => simp [fitted]
  | succ t ih =>
    have h := ih (w.bend b T.length) (b+w.width+T.length) (T++w.extra a b)
    rw [fitted,List.length_append,done_len]
    rw [List.length_append,extra_len] at h
    simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul] at h ⊢
    rw [Nat.mul_comm w.speed t] at h ⊢
    simp only [Nat.mul_assoc] at h ⊢
    omega

end Mode
end IBLP.Shift.Tiles
