import YNext.Translate

/-! The inverse is a total order-theoretic ceiling on the whole
strict segment below 02. No image-membership premise and no
search through a non-computable relation are used. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

open YCompare.Flat (root pair draw root_rank pair_path)

def lowTarget (X : Diagram) (u : Path D X) (v : Shift.R X<Shift.R pair) :
    YCompare.Flat.Target :=
  ⟨X,(fromD u).1,(raw_lt u pair_path).mp v⟩

def lowRead (X : Diagram) (u : Path D X) (v : Shift.R X≤Shift.R pair) :=
  if e : X=pair then root else (YCompare.Flat.inverse
    (lowTarget X u (v.lt_of_ne (fun h => e (YCompare.Flat.same u pair_path h))))).val

theorem lowRead_rank (u : Path D X) (v : Shift.R X≤Shift.R pair) :
    rho (lowRead X u v)=Shift.R X := by
  rw [lowRead];split
  · rename_i e;rw [e,root_rank]
  rename_i e
  let t := lowTarget X u (v.lt_of_ne (fun h => e (YCompare.Flat.same u pair_path h)))
  exact (YCompare.Flat.source_rank (YCompare.Flat.inverse t)).trans
    (congrArg (fun v : YCompare.Flat.Target => Shift.R v.val) (YCompare.Flat.right_inv t))

theorem low_adj (u : Path D X) (v : Shift.R X≤Shift.R pair) :
    rho (lowRead X u v)≤rho s ↔ Shift.R X≤Shift.R (translate s) := by
  rw [lowRead_rank]
  rcases le_or_gt (rho s) (rho root) with q|q
  · rw [translate_low q]
  have a : Shift.R X≤rho s := v.trans (root_rank.ge.trans q.le)
  exact iff_of_true a (a.trans (translate_cost s))

def over (s : GeneratedExpr) :=
  match leTest s root with
  | .isTrue _ => raised root
  | .isFalse _ => s

theorem over_adj : rho (over t)≤rho s ↔ rho t≤rho s ∧ rho root<rho s := by
  rw [over];split <;> rename_i e _
  · rw [raised_eq,Order.succ_le_iff]
    exact ⟨fun v => ⟨e.trans v.le,v⟩,fun l => l.2⟩
  exact ⟨fun v => ⟨v,(lt_of_not_ge e).trans_le v⟩,fun l => l.1⟩

theorem high_adj (u : Path D X) (v : Shift.R X<Shift.R IBLP.B) (q : Shift.R pair<Shift.R X) :
    rho (over (reverse X u v))≤rho s ↔ Shift.R X≤Shift.R (translate s) := by
  rw [over_adj,reverse_adj]
  rcases le_or_gt (rho s) (rho root) with e|e
  · rw [translate_low e]
    exact iff_of_false (fun a => a.2.not_ge e) (e.trans_lt (root_rank.trans_lt q)).not_ge
  rw [above_eq e];exact and_iff_left e

def decodeRaw (X : Diagram) (u : Path D X) (v : Shift.R X<Shift.R IBLP.B) :=
  match coversTest u pair_path with
  | .isTrue h => lowRead X u h
  | .isFalse _ => over (reverse X u v)

theorem adj (u : Path D X) (v : Shift.R X<Shift.R IBLP.B) :
    rho (decodeRaw X u v)≤rho s ↔ Shift.R X≤Shift.R (translate s) := by
  rw [decodeRaw];split <;> rename_i e _
  · exact low_adj u e
  exact high_adj u v (lt_of_not_ge e)

abbrev Below := Beneath IBLP.B

theorem below (x : Below) : Shift.R x.val<Shift.R IBLP.B :=
  (raw_lt (below_path Path.belowB x) Path.belowB).mpr x.property.2

def decode (x : Below) := decodeRaw x.val (below_path Path.belowB x) (below x)

theorem galois (x : Below) (s : GeneratedExpr) :
    rho (decode x)≤rho s ↔ Shift.R x.val≤Shift.R (encode s).val :=
  adj _ _

theorem covers (x : Below) : Shift.R x.val≤Shift.R (encode (decode x)).val :=
  (galois x _).mp le_rfl

theorem decode_encode (s : GeneratedExpr) : decode (encode s)=s := by
  have h := (galois (encode s) s).mpr le_rfl
  exact rho_inj (le_antisymm h (le_of_not_gt (fun v =>
    (strict v).not_ge (covers (encode s)))))

theorem monotone {x y : Below} (h : Shift.R x.val≤Shift.R y.val) :
    rho (decode x)≤rho (decode y) := (galois _ _).mpr (h.trans (covers y))

theorem cofinal (x : Below) : priorTo IBLP.B x (encode (raised (decode x))) := by
  have h : rho (decode x)<rho (raised (decode x)) := by rw [raised_eq];exact Order.lt_succ _
  exact (raw_lt (below_path Path.belowB x) (translate_valid _)).mp
    ((covers x).trans_lt (strict h))

def inImage (x : Below) : Bool := decide ((encode (decode x)).val=x.val)

theorem inImage_iff (x : Below) : inImage x=true ↔ ∃ s, encode s=x := by
  rw [inImage,decide_eq_true_eq]
  constructor
  · intro e;exact ⟨_,Subtype.ext e⟩
  rintro ⟨s,rfl⟩;rw [decode_encode]

#print axioms decode
#print axioms galois
#print axioms decode_encode
#print axioms cofinal
#print axioms inImage_iff
end YNext.Book
