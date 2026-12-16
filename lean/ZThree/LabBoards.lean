import ZThree.LabEnumeration

/-! Canonical object-valued records for a marked board. The first
coordinate is the actual number-code of the arithmetic part. The
other three tables store only active positions, outgoing hot maps,
and maps of nonempty rays. -/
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
variable {S : Space D}

noncomputable section

def board (D : Basis M) [OrderedBasis D] (n : M.N) (l g r : Obj D) :=
  pair (natObj D n) (pair l (pair g r))

def sheet (d : Obj D) : M.N := digit (fstOf d)
def labels (d : Obj D) := fstOf (sndOf d)
def arrows (d : Obj D) := fstOf (sndOf (sndOf d))
def rays (d : Obj D) := sndOf (sndOf (sndOf d))

def pos (d : Obj D) (i : M.N) := getN (labels d) i
def J (d : Obj D) (i : M.N) := getN (arrows d) i
def addr (D : Basis M) [OrderedBasis D] (i j : M.N) := pair (natObj D i) (natObj D j)
def rayAt (d : Obj D) (i j : M.N) := valOf (rays d) (addr D i j)

@[simp] theorem sheet_board (n : M.N) : sheet (board D n d s u)=n := by simp [sheet,board]
@[simp] theorem labels_board (n : M.N) : labels (board D n d s u)=d := by simp [labels,board]
@[simp] theorem arrows_board (n : M.N) : arrows (board D n d s u)=s := by simp [arrows,board]
@[simp] theorem rays_board (n : M.N) : rays (board D n d s u)=u := by simp [rays,board]

theorem cert_board (k : Numeric H τ a) (l : Datum H τ x) (g : Datum H τ y) (r : Datum H τ z) :
    Datum H τ (fun u => board D (a u) (x u) (y u) (z u)) :=
  k.pair (l.pair (g.pair r))

theorem cert_sheet (k : Datum H τ x) : Numeric H τ (fun u => sheet (x u)) :=
  k.first.digit
theorem cert_labels (k : Datum H τ x) : Datum H τ (fun u => labels (x u)) :=
  k.second.first
theorem cert_arrows (k : Datum H τ x) : Datum H τ (fun u => arrows (x u)) :=
  k.second.second.first
theorem cert_rays (k : Datum H τ x) : Datum H τ (fun u => rays (x u)) :=
  k.second.second.second
theorem cert_pos (k : Datum H τ x) (i : Numeric H τ a) :
    Datum H τ (fun u => pos (x u) (a u)) := (cert_labels k).fetch i
theorem cert_J (k : Datum H τ x) (i : Numeric H τ a) :
    Datum H τ (fun u => J (x u) (a u)) := (cert_arrows k).fetch i
theorem cert_addr (l : Numeric H τ a) (q : Numeric H τ b) :
    Datum H τ (fun u => addr D (a u) (b u)) := l.pair q
theorem cert_rayAt (k : Datum H τ x) (l : Numeric H τ a) (q : Numeric H τ b) :
    Datum H τ (fun u => rayAt (x u) (a u) (b u)) := (cert_rays k).val (cert_addr l q)

theorem labels_in (s : counts D < S) (p : Inside S d) : Inside S (labels d) :=
  closed_data s (closed_data s p (snd_prior _)) (fst_prior _)
theorem arrows_in (s : counts D < S) (p : Inside S d) : Inside S (arrows d) :=
  closed_data s (closed_data s (closed_data s p (snd_prior _)) (snd_prior _)) (fst_prior _)
theorem rays_in (s : counts D < S) (p : Inside S d) : Inside S (rays d) :=
  closed_data s (closed_data s (closed_data s p (snd_prior _)) (snd_prior _)) (snd_prior _)

theorem board_in {n : M.N} (l : Limit S) (o : counts D < S) (e : Inside S d)
    (f : Inside S s) (g : Inside S u) : Inside S (board D n d s u) :=
  in_pair l ((inside_ordinal.mpr o).down (nat_mem _ _)) (in_pair l e (in_pair l f g))

end
#print axioms cert_board
#print axioms cert_rayAt
end GapStudy.ThreeSort.Local.Obj.Lab
