/-
Proofs adapted from BareGap/Restriction in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
The additional segment is reduced to a single ω. The union is a set, but there is no truth table at this last level.
-/
import Carry.OpenRoom

namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}

/-- There are k complete variable bands, one band needed through ω
only at the last target, and one unused numerical band. -/
def headBand (k : ℕ) : Fin (k+2) := (Fin.last k).castSucc
def fee (H : HeadData V) (k : ℕ) : Prices H (k+2) := charge (k+1) (headBand k) (γ H)

theorem fee_eq (H : HeadData V) (k : ℕ) :
    price (moving (headBand k) (γ H)) = fee H k := by
  simp only [price,key,moving,restore,fee,charge,
    if_pos (show (headBand k).val<k+1 from Nat.lt_succ_self k)]
  congr 1
  apply congrArg toLex
  funext i
  exact if_neg (gamma_lt H).ne


def Moment (H : HeadData V) (k : ℕ) (c : U) :=
  ∃ i, Check.NatAt V (k+1) i ∧ Reglue.Pos H i H.omega c

def OmegaCut (H : HeadData V) (k : ℕ) :=
  ∃ S : Reglue.Horizon H, Moment H k S.c

variable {c i j u o : U} {S : Reglue.Horizon H}

theorem after (v : Reglue.Pos H i H.omega c) (h : Check.NatAt V (k+1) i) :
    Mem V H.height c ∧ Endpoint.Limit V c := by
  obtain ⟨A⟩ := Block.ofPrefix v.cert
  obtain ⟨z,m,q⟩ := PacketTower.zero H
  obtain ⟨r,w⟩ := A.total i z ⟨H.height_ord.1 _ (omega_below H) _ m,.inr ⟨rfl,m⟩⟩
  have u := Reglue.pos_of_row A v.left v.right w
  have rc := (A.typed w).2
  have a : Mem V H.height c := (Reglue.pos_cut u h).elim (fun l => v.rank.1 _ rc _ l)
    (fun e => e.symm ▸ rc)
  refine ⟨a,?_⟩
  intro x l
  obtain ⟨e,f,s⟩ := A.onto x l
  rcases (A.typed s).1.2 with b|⟨rfl,b⟩
  · exact ⟨r,(A.cmp _ _ _ s _ _ _ w).2.mpr (.inl b),rc⟩
  obtain ⟨p,d,t⟩ := PacketTower.omega_open H f b
  obtain ⟨p',y⟩ := A.total e p ⟨H.height_ord.1 _ (omega_below H) _ t,.inr ⟨rfl,t⟩⟩
  exact ⟨p',(A.cmp _ _ _ s _ _ _ y).2.mpr (.inr ⟨rfl,d⟩),(A.typed y).2⟩

theorem omega_of_loose (H : HeadData V) (s : Reglue.NoBound H (k+2)) : OmegaCut H k := by
  obtain ⟨i,l,c,h,m,v,D,_⟩ := (Reglue.noBound_iff H).mp s _ (omega_below H)
  obtain ⟨t,u,E,_⟩ := D.cutoff v h (omega_below H) (.inr ⟨rfl,m⟩)
  obtain ⟨hi,lim⟩ := after u h
  obtain ⟨g,b,e⟩ := drop_last H E.F.run lim (fun z => z _ hi)
  obtain ⟨a,d,r⟩ := E.headRow
  exact ⟨⟨t,g,E.last,b,⟨a,d,(e _ hi _ _ _).mp r⟩,lim⟩,i,h,u⟩

theorem first_book (u : Moment H k S.c) :
    ∃ b, S.Cell b ∧ (∀ i<k, Piece V H.height H.carrier H.omega b (i+1)) := by
  obtain ⟨i,n,v⟩ := u
  obtain ⟨A⟩ := Block.ofPrefix v.cert
  obtain ⟨z,l,_⟩ := PacketTower.zero H
  obtain ⟨t,w⟩ := A.total i z ⟨H.height_ord.1 _ (omega_below H) _ l,.inr ⟨rfl,l⟩⟩
  have a := Reglue.pos_of_row A v.left v.right w
  obtain ⟨g,b,e,r,_⟩ := S.run.cut H (A.typed w).2
  obtain ⟨v,t',p⟩ := S.anc
  obtain ⟨D,d⟩ := Reglue.makeBook H r ⟨v,t',(e.same (Reglue.pos_cut a n) _ _ _).mp p⟩
  obtain ⟨j,k,w⟩ := r.2.2.2.2
  exact ⟨D.last,d.symm ▸ (show S.Cell b from ⟨t,j,k,(e.same (.inr rfl) _ _ _).mpr w⟩),
    fun _ j => D.all_earlier a n j⟩

#print axioms omega_of_loose
#print axioms first_book
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
