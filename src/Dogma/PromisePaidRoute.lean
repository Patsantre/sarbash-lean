import Dogma.PromiseRouted
import Dogma.PromiseTitle



set_option autoImplicit false
namespace Dogma.Personal.Routes.Choice.Settled
open Promise Transfer Transfer.Single Secondary.Means

def fresh (k : Packet) (e : Item Delivery) := unassigned k e.uid

def after (k : Packet) (e : Item Delivery) (u : Suit) : Tape.Balance :=
  ⟨⟨k.debt.due-e.what.units,u.qty-e.what.units⟩,0,0⟩

def confirmed (c : Cover) (k : Packet) (d : Replacement.Attributes)
    (t : Moment) (e : Item Delivery) (n : Nat) (u : Suit) :=
  k.debt.component==.principal && u.instrument != k.debt.principal.key && fresh k e &&
  Single.ordered k.debt d e t && Tape.valid c k.debt u k.cut (Single.post e) &&
  decide (0<e.what.units ∧ e.what.units≤n ∧ n≤u.qty ∧ n≤k.debt.due)

def collect (c : Cover) (k : Packet) (d : Replacement.Attributes)
    (t : Moment) (e : Item Delivery) (n : Nat) :=
  (recover c k.debt k.cut).bind fun u =>
    if confirmed c k d t e n u then
      result (fund c k.debt d e (after k e u)) t
    else none

theorem evidence (c k d t e n z) :
    collect c k d t e n=some z ↔ ∃ u,
      recover c k.debt k.cut=some u ∧ confirmed c k d t e n u=true ∧
      Law (fund c k.debt d e (after k e u)) t ∧ made (fund c k.debt d e (after k e u))=z := by
  simp only [collect,Option.bind_eq_some,←title]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  cases h : confirmed c k d t e n u <;> simp [h]

theorem amount (c k d t e n z) (h : collect c k d t e n=some z) :
    e.what.forKey=c.guaranty.id ∧ e.what.forKey≠k.debt.principal.key ∧
    e.what.giver=c.guaranty.surety ∧ e.what.recipient=k.debt.principal.creditor ∧
    z.successor.units=e.what.units ∧ z.held+z.successor.units=k.debt.due ∧
    z.successor.units≤n ∧ z.date=e.time ∧ z.terms=d ∧
    z.successor={k.debt.principal with creditor:=c.guaranty.surety,units:=e.what.units} := by
  obtain ⟨u,q,g,b⟩ := (evidence ..).mp h
  obtain ⟨_,_,rfl⟩ := (recover_iff ..).mp q
  have r := (title ..).mpr b
  obtain ⟨_,_,_,_,terms,date,payment,s,_⟩ := extent _ _ _ r
  have instrument := (fixedInstrument _ _ _ r).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,addr,_⟩,_⟩ := b.1
  simp only [confirmed,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,and_assoc] at g
  obtain ⟨_,dif,_,_,v,_,paid,_,le⟩ := g
  simp only [Tape.valid,Tape.addressed,Single.post,Bool.and_eq_true,Bond.direct,beq_iff_eq] at v
  have p : e.what.forKey=c.guaranty.id := v.2.1.1.1.1.2
  have giver : e.what.giver=c.guaranty.surety := v.2.1.1.1.2
  change z.successor.units=k.debt.due-(k.debt.due-e.what.units) at payment
  have exactPayment : k.debt.due-(k.debt.due-e.what.units)=e.what.units := by omega
  simp only [fund,Single.record,after,exactPayment] at instrument
  exact ⟨p,by rw [p];exact dif,giver,addr,payment.trans exactPayment,s,by omega,date,terms,instrument⟩

structure Record where
  kind : Source
  limit : Option Nat
  title : Option Transfer.Result
  deriving Repr, DecidableEq
def record (c : Cover) (k : Packet) (d : Replacement.Attributes) (t : Moment)
    (e : Item Delivery) (r : Source × Option Nat) : Record :=
  ⟨r.1,r.2,r.2.bind (collect (selected c r.1) k d t e)⟩

def contractCase (c k v a d t e) :=
  (written c k v a).map (List.map (record c k d t e))
def receipt (o : PublicOrder) (t : Moment) (e : Item Delivery) :=
  PublicPrice.after o.purchase [e] && e.time.through t

def orderCase (o id k v a d t e) :=
  if receipt o t e then
    (legal o id k v a).map (List.map (record (PublicPrice.cover o id) k d t e))
  else none

theorem dates (o id k v a d t e xs) (h : orderCase o id k v a d t e=some xs) :
    o.purchase.concluded.earlier e.time=true ∧ e.uid≠o.purchase.origin ∧ e.time.through t=true := by
  unfold orderCase at h
  split at h
  · rename_i yes
    simpa [receipt,PublicPrice.after,and_assoc] using yes
  contradiction

theorem identifiers (o id k v a d t e xs) (h : orderCase o id k v a d t e=some xs) :
    unassigned k o.purchase.origin=true ∧ e.uid≠o.purchase.origin := by
  have n := (dates _ _ _ _ _ _ _ _ _ h).2.1
  unfold orderCase at h
  split at h <;> try contradiction
  obtain ⟨_,z,_⟩ := Option.map_eq_some'.mp h
  exact ⟨purchaseKeys _ _ _ _ _ _ z,n⟩

theorem supply (o id k v a d t e xs) (h : orderCase o id k v a d t e=some xs)
    (q : Origin.Assembly) (agree : Origin.Agreed q)
    (seller : q.first=o.purchase.seller) (buyer : q.second=o.purchase.buyer) :
    Sale.admitted ⟨o.purchase,q,[e],t⟩=true := by
  obtain ⟨date,uid,known⟩ := dates _ _ _ _ _ _ _ _ _ h
  have cut : o.purchase.concluded.through t=true := by
    rw [Moment.before_iff] at date
    rw [Moment.through_iff] at known ⊢
    omega
  unfold orderCase at h
  split at h <;> try contradiction
  obtain ⟨rs,r,_⟩ := Option.map_eq_some'.mp h
  simp only [legal] at r
  split at r <;> try contradiction
  rename_i g
  obtain ⟨y,ok⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true ..).mp g).2
  obtain ⟨_,_,_,ne,pos,_,_,_⟩ :=
    (Sale.admission _).mp (PublicPrice.admitted _ _ _ _ _ _ ok q agree seller buyer)
  apply (Sale.admission _).mpr
  exact ⟨agree,seller,buyer,ne,pos,cut,.cons _ _ .nil (by simp),
    fun x mem _ => by have eq : x=e := (by simpa using mem); subst x; exact ⟨date,uid⟩⟩

theorem member (c k d t e) (rs : List (Source × Option Nat)) (s n z) : Record.mk s (some n) (some z) ∈
    rs.map (record c k d t e) ↔ (s,some n)∈rs ∧ collect (selected c s) k d t e n=some z := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨r,m⟩,a,g⟩
    simp only [record,Record.mk.injEq] at g
    obtain ⟨rfl,rfl,ok⟩ := g
    exact ⟨a,ok⟩
  rintro ⟨h,p⟩
  exact ⟨_,h,by simp [record,p]⟩

theorem distinctMode (c x d a t e w z) (h : Single.process c x d a t e=some (w,z)) :
    c.guaranty.route=.solidary := by
  obtain ⟨_,g,_⟩ := (Single.trace ..).mp h
  obtain ⟨_,_,r,_⟩ := (Tape.permitted ..).mp g
  exact r
end Dogma.Personal.Routes.Choice.Settled
