import ZThree.Authorize

/-! All possible keys of a given board admit an internally
finite enumeration. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

open scoped Classical
open Terms

noncomputable def keyAt (D : Basis M) [OrderedBasis D] (n : M.N) : Obj D :=
  let B := D.B.ar.raw
  let x := B.left n
  let p := B.right n
  if x=B.zero then top D else if x=B.S B.zero then addr D (B.left p) (B.right p)
    else rayKey D (B.left p) (B.right p)

theorem cert_keyAt [_root_.Countable M.R] [_root_.Countable M.F] (t : History.TrueArithmetic M)
    (d : Numeric H τ a) : Datum H τ (fun z => keyAt D (a z)) := by
  have f := op1 (t:=t) (fun Y x => Y.raw.left x) (coord (n:=1) 0).left d
  have g := op1 (t:=t) (fun Y x => Y.raw.right x) (coord (n:=1) 0).right d
  have x := op1 (t:=t) (fun Y x => Y.raw.left x) (coord (n:=1) 0).left g
  have y := op1 (t:=t) (fun Y x => Y.raw.right x) (coord (n:=1) 0).right g
  exact numeric_ite f Numeric.zero Datum.top
    (numeric_ite f Numeric.one (cert_addr x y) (cert_rayKey x y))

theorem key_zero (D : Basis M) [OrderedBasis D] :
    keyAt D (D.B.pack D.B.zero D.B.zero)=top D := by
  unfold keyAt
  dsimp only [Local.Ground.pack]
  rw [D.B.ar.raw.left_pair,if_pos rfl]

theorem key_address (D : Basis M) [OrderedBasis D] (i j : M.N) :
    keyAt D (D.B.pack D.B.one (D.B.pack i j))=addr D i j := by
  unfold keyAt
  dsimp only [Local.Ground.pack,Local.Ground.one]
  rw [D.B.ar.raw.left_pair,D.B.ar.raw.right_pair,D.B.ar.raw.left_pair,
    D.B.ar.raw.right_pair,if_neg (D.B.ar.succ_ne _),if_pos rfl]

theorem key_ray (D : Basis M) [OrderedBasis D] (i j : M.N) :
    keyAt D (D.B.pack (D.B.succ D.B.one) (D.B.pack i j))=rayKey D i j := by
  unfold keyAt
  dsimp only [Local.Ground.pack,Local.Ground.one,Local.Ground.succ]
  rw [D.B.ar.raw.left_pair,D.B.ar.raw.right_pair,D.B.ar.raw.left_pair,D.B.ar.raw.right_pair,
    if_neg (D.B.ar.succ_ne _),if_neg (fun e => D.B.ar.succ_ne _ (D.B.ar.succ_inj e))]

#print axioms cert_keyAt
#print axioms key_ray

theorem key_limit (B : Arith.World) (n : B.N) :
    ∃ r : B.N, B.raw.pair 0 0 ≤ r ∧
      (∀ i, i ≤ n → ∀ j, j ≤ B.raw.S 1 → B.raw.pair 1 (B.raw.pair j i) ≤ r) ∧
      ∀ i j, i ≤ n → j ≤ n → B.raw.pair (B.raw.S 1) (B.raw.pair i j) ≤ r := by
  let x := max n (B.raw.S 1)
  let y := max (B.raw.S 1) (B.raw.pair x x)
  have l : 1 ≤ B.raw.S 1 := (succ_gt _).le
  have w : n ≤ x := le_max_left _ _
  have p : B.raw.S 1 ≤ x := le_max_right _ _
  have q : B.raw.S 1 ≤ y := le_max_left _ _
  have r : B.raw.pair x x ≤ y := le_max_right _ _
  exact ⟨_,pair_bound B _ _ y (zero_bound _ _) (zero_bound _ _),
    fun i a j b => pair_bound B _ _ y (l.trans q)
      ((pair_bound B j i x (b.trans p) (a.trans w)).trans r),
    fun i j a b => pair_bound B _ _ y q
      ((pair_bound B i j x (a.trans w) (b.trans w)).trans r)⟩

def IsKey (t : History.TrueArithmetic M) (n : M.N) (k : Obj D) :=
  k=top D ∨ (∃ i : (digits D t).N, i ≤ n ∧
    (k=address D 0 i ∨ k=address D 1 i ∨ k=address D 2 i)) ∨
    ∃ i j : (digits D t).N, i ≤ n ∧ j ≤ n ∧ k=rayKey D i j

theorem key_cover (D : Basis M) [OrderedBasis D] (t : History.TrueArithmetic M) (n : M.N) :
    ∃ r, Here (D:=D) r ∧ ∀ k, IsKey (D:=D) t n k →
      ∃ i, mem (natObj D i) r ∧ keyAt D i=k := by
  obtain ⟨r,z,h,q⟩ := key_limit (digits D t) n
  refine ⟨_,nat_mem D (r+1),?_⟩
  rintro k (rfl|⟨i,s,e⟩|⟨i,j,l,m,rfl⟩)
  · exact ⟨_,(num_le (D:=D) t _ _).mpr z,key_zero D⟩
  · rcases e with rfl|rfl|rfl
    · exact ⟨_,(num_le (D:=D) t _ _).mpr (h i s 0 (zero_bound _ _)),key_address D _ _⟩
    · exact ⟨_,(num_le (D:=D) t _ _).mpr (h i s 1 (succ_gt _).le),key_address D _ _⟩
    exact ⟨_,(num_le (D:=D) t _ _).mpr (h i s _ le_rfl),key_address D _ _⟩
  exact ⟨_,(num_le (D:=D) t _ _).mpr (q i j l m),key_ray D _ _⟩

#print axioms key_cover
end GapStudy.ThreeSort.Local.Obj.Lab
