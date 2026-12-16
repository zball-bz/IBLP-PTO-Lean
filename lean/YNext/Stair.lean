import YNext.Inert

/-! The complete cofinal sequence below 01. Family k contains k+1 rows.
The logical left and right columns are numbered from zero, physical
rows are numbered from one. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

namespace Stair
open WF030 Tiles Tiles.Mode

def spine : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | k+4 => spine (k+3)+k+1

def start (k : ℕ) := spine (k+3)

def col (k : ℕ) : ℕ → ℕ
  | 0 => spine (k+2)
  | i+1 => start k+i

def addr (k t : ℕ) := start k + t

def layer (k : ℕ) := IBLP.expand four k

def trail : ℕ → List ℕ
  | 0 => [2]
  | k+1 => trail k++[start k]

theorem rising : StrictMono spine := by
  apply strictMono_nat_of_lt_succ
  intro i
  match i with
  | 0 | 1 | 2 => decide
  | i+3 => rw [spine.eq_5];omega

theorem next (k : ℕ) : start (k+1)=start k+k+1 := by
  change spine (k+4)=_
  rfl

theorem start_mono : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [next];omega

theorem start_ge (k : ℕ) : 3≤start k :=
  start_mono.monotone (Nat.zero_le k)

theorem len (k : ℕ) : (trail k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trail,List.length_append,ih,List.length_singleton]

theorem entry (k : ℕ) (l : j < (trail k).length) : (trail k)[j]=spine (j+2) := by
  suffices ∀ k j, j < (trail k).length → (trail k)[j]?=some (spine (j+2)) from
    Option.some.inj ((List.getElem?_eq_getElem l).symm.trans (this k j l))
  intro m
  induction m with
  | zero => intro j v; obtain rfl : j=0 := by rw [len] at v;omega
            rfl
  | succ m ih =>
    intro j g
    by_cases b : j<(trail m).length
    · rw [trail,List.getElem?_append_left b,ih j b]
    have eq : j=(trail m).length := by rw [len] at b g ⊢;omega
    subst j
    rw [trail,List.getElem?_append_right le_rfl,Nat.sub_self]
    change some (start m)=_
    rw [len];rfl

theorem continuation (k t : ℕ) :
    layer (k+t)=layer k++(narrow 0).fitted (start k) (start (k+1)) (trail k) t := by
  induction k generalizing t with
  | zero => rw [Nat.zero_add,layer,Tiles.A_expand];rfl
  | succ k ih =>
    have h := ih 1
    rw [fitted,fitted,List.append_nil] at h
    rw [show k.succ+t=k+(t+1) by omega,ih (t+1),fitted,←List.append_assoc,←h,trail]
    rw [show start (k+1)+(narrow 0).width+(trail k).length=start (k+1+1) by
      rw [len,next (k+1)];change start (k+1)+1+(k+1)=_;omega]
    rfl

def bottom (k : ℕ) := quad 0 1 (start k) (start (k+1))
theorem step (k : ℕ) :
    layer (k+1) = layer k ++ family (start (k+1)) (bottom k) (trail k) := by
  rw [continuation k 1,fitted,fitted,List.append_nil,done,more,List.append_nil]
  rfl

theorem size (k : ℕ) : (layer k).length+1=start (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [step,List.length_append,fam_len,len,next (k+1)]
    omega

theorem edge (k : ℕ) : (layer k).length=addr k k := by
  have l := size k
  rw [next] at l
  unfold addr
  omega

theorem path (k : ℕ) : Path IBLP.D (layer k) := by
  have g : Path IBLP.D four := Path.belowB.trans (Path.append four _)
  have f := sound030.ofPath g
  have t := fs_path f k
  rw [fs,if_neg (by decide : (active four).pivot≠0)] at t
  exact g.trans t

theorem old (h : i≤k) : layer i <+: layer k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [continuation i t];exact List.prefix_append _ _

theorem road (k : ℕ) : Road (layer k) 1 (trail k) (start k) := by
  induction k with
  | zero => exact Tiles.A_road
  | succ k ih =>
    have u := fit_road (w:=narrow 0) ih (size k)
    rw [done,more,List.append_nil] at u
    rw [step,trail];exact u

theorem data (k : ℕ) : FamilyData (bottom k) (start (k+1)) (trail k) :=
  (road k).data (by decide) (start_mono (Nat.lt_succ_self _))

theorem expanded (k : ℕ) (q : t≤k+1) :
    line (layer (k+1)) (addr (k+1) t)=native (start (k+1)) (bottom k) (trail k) t := by
  rw [step]
  exact fam_line _ (size k) _ (by rw [len];exact q)

theorem live (h : k≤n) (q : t≤k) : Site (layer n) (addr k t) := by
  have l := start_ge k
  have b := (old h).length_le
  rw [edge] at b
  unfold Site addr at *
  constructor <;> omega

theorem at_stage (h : k≤n) (q : t≤k) :
    line (layer n) (addr k t)=line (layer k) (addr k t) :=
  lineInitial (old h) (live le_rfl q).2 (live le_rfl q).1

structure Profile (k t : ℕ) (r : Line) : Prop where
  count : r.count=t+2
  period : r.period=if t=k then t+2 else t+3
  front : ∀ i, i≤t+2 → r.atN i=spine i
  back : ∀ i, i≤t+1 → r.dst i=col k i

theorem visible (k : ℕ) (q : t≤k+1) :
    Profile (k+1) t (native (start (k+1)) (bottom k) (trail k) t) := by
  let f := data k
  have l : t≤(trail k).length := by rw [len];exact q
  have c := f.count l
  rw [show (bottom k).count=2 by rfl,Nat.add_comm 2 t] at c
  refine ⟨c,?_,?_,?_⟩
  · rcases l.eq_or_lt with rfl|u
    · rw [if_pos (len k),←f.mid rfl,c]
    rw [if_neg (by rw [len] at u;omega),←f.shortBelow u,c]
  · intro i h
    rcases lt_or_ge i 2 with y|y
    · rw [f.leftPoint l (show i<(bottom k).count from y)]
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le y
    rcases (show j<t ∨ j=t by omega) with z|z
    · have e := f.leftNew l z
      change (native _ _ _ t).atN (2+j)=_ at e
      rw [e,entry,Nat.add_comm 2]
    subst j
    have u := f.centerAt l
    rw [Line.center,c,Nat.add_comm t] at u
    rw [u]
    rcases l.eq_or_lt with eq|lt
    · rw [eq,pathEnd,len]
      change start k=spine _
      rw [show 2+(k+1)=k+3 by omega];rfl
    rw [pathSucc lt,entry,Nat.add_comm 2]
  intro i h
  match i with
  | 0 => rw [f.headAt l];rfl
  | 1 => rw [f.rightPoint l (show 1<(bottom k).count from Nat.lt_succ_self _)];rfl
  | j+2 =>
    have e := f.rightNew l (show j<t by omega)
    change (native _ _ _ t).dst (2+j)=_ at e
    rw [Nat.add_comm j,e,Nat.add_comm 2 j]
    change start (k+1)+1+j=start (k+1)+(j+1)
    omega

theorem profile (h : k≤n) (q : t≤k) :
    Profile k t (line (layer n) (addr k t)) := by
  rw [at_stage h q]
  cases k with
  | zero =>
    obtain rfl : t=0 := by omega
    refine ⟨rfl,rfl,?_,?_⟩
    · intro i l
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl
    intro i l
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
  | succ k => rw [expanded k q];exact visible k q

#print axioms profile
end Stair
end YNext
