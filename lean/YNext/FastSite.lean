import IBLP030

/-! A verified implementation improvement. The proof-friendly pin
definition constructs copies far past the stage being inspected.
On framed inputs a single scan of the required prefix suffices.
Outside that case the algorithm uses the original definition. -/
namespace YNext.Fast
open IBLP
variable {X : Diagram} {p i j v : Nat}

def shaped (r : Line) (n : Nat) : Decidable (Shape r n) :=
  decidable_of_iff (r.pts.Pairwise (·<·) ∧ r.pts.getLast?=some n ∧
    0<r.period ∧ r.period<r.pts.length ∧ (r.period=1 ∨ r.count=r.period ∨ r.count+1=r.period))
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun s => ⟨s.inc,s.last,s.pos,s.len,s.kind⟩⟩

def validRows (X : Diagram) : Decidable (Rows X) := by
  letI : ∀ j, Decidable (Shape (line X j) j) := fun _ => shaped _ _
  apply decidable_of_iff (∀ j, j<X.length+1 → 1≤j → Shape (line X j) j)
  exact ⟨fun h j b c => h j (Nat.lt_succ_of_le c) b,fun h j b c => h j c (Nat.le_of_lt_succ b)⟩

def framed (X : Diagram) : Decidable (Frame X) := by
  letI : Decidable (Rows X) := validRows X
  letI : Decidable (Ready X) := by unfold Ready;dsimp only;infer_instance
  exact decidable_of_iff (Ready X ∧ Rows X) ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun f => ⟨f.ready,f.rows⟩⟩

def scanTo (X : Diagram) (i v : Nat) :=
  let raw := (copies X i).dropLast.drop (X.length-1)
  let k := v-X.length
  (scan k X.dropLast (List.replicate (X.length-1) []) (raw.take k)).length+1

theorem scanned (a : Frame X) (e : v≤(copies X i).length) :
    scanTo X i v=(cursor X (v-X.length)).out.length+1 := by
  have u := cursor.run X 0 (v-X.length)
  have h : pushLine id=id := by funext r;simp [pushLine]
  have l : v-X.length≤(copies X i).length-X.length := Nat.sub_le_sub_right e _
  have q : (List.range' X.length ((copies X i).length-X.length)).take (v-X.length)=
      List.range' X.length (v-X.length) := by
    apply List.ext_getElem
    · rw [List.length_take,List.length_range',List.length_range',Nat.min_eq_left l]
    intro j u b
    rw [List.getElem_take,List.getElem_range',List.getElem_range']
  rw [scanTo,a.raw,←List.map_take,q]
  simp only [cursor,Editor.start,h,List.map_id_fun,id_eq,Nat.add_zero,Nat.zero_add] at u
  rw [u]

theorem fast (a : Frame X) (l : X.length≤v) (e : v≤(copies X i).length) :
    pin X v=scanTo X i v := by
  rw [scanned a e,pin,stage,cursor.front a.ne _ (by omega),Nat.add_sub_of_le l,Nat.sub_self,
    Nat.add_zero]

def siteRun (X : Diagram) (m : Nat) (v : Nat) :=
  match m with
  | 0 => v
  | i+1 =>
    let t := send X (i+1) v
    if t≤X.length then t else
    if t≤(copies X (i+1)).length then
      match framed X with
      | .isTrue _ => scanTo X (i+1) t
      | .isFalse _ => pin X t
    else pin X t

theorem site_eq : @IBLP.site=@siteRun := by
  funext X m v
  cases m with
  | zero => rfl
  | succ i =>
    rw [siteRun,IBLP.site,Function.comp_apply]
    split
    · rename_i h;exact pinFixed h
    rename_i l
    split
    · rename_i u
      split
      · rename_i a _;exact fast a (Nat.le_of_not_ge l) u
      rfl
    rfl

#print axioms site_eq
end YNext.Fast
