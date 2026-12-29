import Dogma.CustodyOpen



set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference


structure Archive where
  book : Ledger
  message : Option Reply

def build (i : Input) (g : Meeting.Step) : Archive :=
  ⟨Meeting.append i g,i.offer.bind Offer.reply⟩

def retainedNumber (a : Archive) := a.message.bind statedNumber

def confirms (i : Input) (d : DebtPaper) (o : Offer) (r : Reply) (k : Key) :=
  k==d.number && o.papers.original==some d && o.papers.available &&
  r.address.event==o.act.uid && r.address.debt==o.act.what.forKey &&
  r.address.sender==o.act.what.recipient && r.address.recipient==o.act.what.giver &&
  o.act.time.through r.address.whenAt && r.address.whenAt.through i.ledger.file.cut &&
  d.atTime.through o.act.time && d.debt==o.act.what.forKey &&
  d.madeBy==o.act.what.giver && d.issuedTo==o.act.what.recipient

def Confirms (i : Input) (d : DebtPaper) (o : Offer) (r : Reply) (k : Key) :=
  k=d.number ∧ o.papers.original=some d ∧ o.papers.available=true ∧
  r.address.event=o.act.uid ∧ r.address.debt=o.act.what.forKey ∧
  r.address.sender=o.act.what.recipient ∧ r.address.recipient=o.act.what.giver ∧
  o.act.time.through r.address.whenAt=true ∧ r.address.whenAt.through i.ledger.file.cut=true ∧
  d.atTime.through o.act.time=true ∧ d.debt=o.act.what.forKey ∧
  d.madeBy=o.act.what.giver ∧ d.issuedTo=o.act.what.recipient

theorem confirms_iff (i d o r k) : confirms i d o r k=true ↔ Confirms i d o r k := by
  simp [confirms,Confirms,and_assoc]

def unspent (a : Archive) :=
  (retainedNumber a).all fun k =>
    a.book.entries.all fun e => ((visible a.book.file.cut e).bind statedNumber) != some k

def Unused (a : Archive) :=
  ∀ k,retainedNumber a=some k →
    ∀ e ∈ a.book.entries,(visible a.book.file.cut e).bind statedNumber≠some k

theorem unspent_iff (a) : unspent a=true ↔ Unused a := by
  cases h : retainedNumber a <;> simp [unspent,Unused,h,Option.all,List.all_eq_true]

def reconcile (i : Input) (d : DebtPaper) (o : Offer) (g : Meeting.Step) :=
  o.reply.all (fun r => (statedNumber r).all (confirms i d o r)) && unspent (build i g)

def Intact (i : Input) (d : DebtPaper) (o : Offer) (g : Meeting.Step) :=
  (∀ r,o.reply=some r → ∀ k,statedNumber r=some k → Confirms i d o r k) ∧
    Unused (build i g)

theorem intact (i d o g) : reconcile i d o g=true ↔ Intact i d o g := by
  cases j : o.reply with
  | none => simp [j,reconcile,Intact,Option.all,unspent_iff]
  | some r =>
    cases h : statedNumber r <;>
      simp [j,reconcile,Intact,Option.all,unspent_iff,h,confirms_iff]

theorem stored {i : Input} {o r k} (g) (m : i.offer=some o)
    (a : o.reply=some r) (b : statedNumber r=some k) :
    retainedNumber (build i g)=some k := by
  simp [retainedNumber,build,m,a,b]

theorem forbidden {i : Input} {o r k} (g d) (m : i.offer=some o)
    (a : o.reply=some r) (b : statedNumber r=some k) (p : Intact i d o g) :
    ∀ e ∈ (Meeting.append i g).entries,(visible g.cut e).bind statedNumber≠some k :=
  p.2 k (stored g m a b)

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
