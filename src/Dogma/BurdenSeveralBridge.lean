import Dogma.OffsetAddressed
import Dogma.PluralRequests
import Dogma.BurdenSeveralShares
import Dogma.LossFractionTable



set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Plural.BurdenSeveral
open External.Schedule ShareBack Fraction Insolvent



def history (f : Entry) (c : Moment) := f.steps.filter (Contract.insideTransfer f.b.file c)

structure Matches (a : Dossier) (d : Case) : Prop where
  file : d.origin.b.file = {Expense.duty a.r with
    group:={(Expense.duty a.r).group with holders:=d.origin.b.file.group.holders}}
  payer : d.origin.payer=a.r.payer
  issued : d.origin.t=a.r.x.asOf
  failed : d.openFor=a.endOf.openFor
  opening : d.openAt=a.endOf.openAt
  closing : d.endRecord=a.endOf.closing
  rows : history d.origin a.cut = history (origin a.r) a.cut

theorem filterBack (f : Entry) (u c : Moment) (p : Person) (le : u.through c=true) :
    receivedBack f u p = repaid f.b.file f.payer p f.t u (history f c) := by
  have included (e : Passive.Step) (v : 0 < fromStep f u p e) :
      Contract.insideTransfer f.b.file c e=true := by
    obtain ⟨act,d,i,t,k⟩ := actualSlip _ _ _ _ v
    have ok : internal f.b.file .payers f.payer p = true := by
      have g := v
      rw [fromStep,ShareBack.contribution,act] at g
      simp only [d,i,t,k,beq_self_eq_true,Bool.true_and,Bool.and_true] at g
      split at g
      · assumption
      contradiction
    have m := (inside ..).mp ok
    have through : e.time.through c=true := by
      simp only [Moment.through_iff] at k le ⊢
      omega
    exact (Contract.occurred ..).mpr
      ⟨through,d,i,_,_,_,_,act,m.2.1,m.1,Ne.symm m.2.2,v⟩
  unfold receivedBack history
  generalize f.steps = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : Contract.insideTransfer f.b.file c e with
    | true => simp only [List.filter,h,repaid,ih]
    | false =>
      have zero : ShareBack.contribution f.b.file f.payer p f.t u e=0 :=
        Nat.eq_zero_of_not_pos (fun pos => by have := included e pos; rw [h] at this; contradiction)
      simp only [List.filter,h,repaid,zero,Nat.zero_add,ih]

theorem Matches.paid {a d} (h : Matches a d) (p u) (le : Moment.through u a.cut=true) :
    receivedBack d.origin u p = receivedBack (origin a.r) u p := by
  rw [filterBack _ _ _ _ le,filterBack (origin a.r) _ _ _ le,h.rows,h.file,h.payer,h.issued]
  generalize history (origin a.r) a.cut = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [repaid,repaid,ih]
    rfl

theorem Matches.nameList {a d} (h : Matches a d) :
    ids d.origin = Expense.names a.r := by
  rw [ids,h.file]; rfl

theorem Matches.face {a d} (h : Matches a d) :
    Rational.amount d = (Expense.duty a.r).face := by
  rw [Rational.amount,h.file]

theorem Matches.received {a d} (h : Matches a d) :
    remitted d a.cut = returned a := by
  rw [remitted,h.failed]
  exact h.paid _ _ (by simp [Moment.through])

theorem Matches.earlier {a d} (h : Matches a d) (g : Grounds a) (p) :
    before d p = prior a p := by
  rw [before,h.closing]
  exact h.paid _ _ g.closed.2.1

theorem Matches.figuresAgree {a d} (h : Matches a d) :
    Rational.lost d a.cut = (figures a).gone ∧
    Risk.finalShare (Rational.base d).origin (Rational.failed d a.cut) = (figures a).each ∧
    Risk.extra (Rational.base d).origin (Rational.failed d a.cut) = (figures a).increment := by
  have n : ids (Rational.base d).origin = Expense.names a.r := h.nameList
  have t : (Rational.base d).origin.b.file.face = (Expense.duty a.r).face := h.face
  simp only [Risk.finalShare,Risk.extra,Risk.left,Rational.failed,Rational.lost,
    Rational.count,n,t,h.face,h.nameList,h.failed,h.received]
  exact ⟨rfl,rfl,rfl⟩

theorem option_ext {α : Type} {x y : Option α} (h : ∀ z, x=some z ↔ y=some z) : x=y := by
  cases x with
  | some z => exact ((h z).mp rfl).symm
  | none =>
    cases e : y with
    | none => rfl
    | some z => cases (h z).mpr e



theorem oldExcluded {a z} (h : divide a=some z) {d : Case}
    (same : d.origin.b.file=Expense.duty a.r) (c s) : ¬Rational.Closed d c s := by
  have paid := ((divide_iff ..).mp h).1.ordinary.1.1
  have plural : (Expense.duty a.r).group.holders.plural=true :=
    (Parties.plural_iff ..).mpr (((JointDuty.determined_iff ..).mp paid.2.1).2.1)
  intro old
  have one : d.origin.b.file.group.holders.others=[] :=
    (Rational.clear _ _ _ old).2.2.1.1.2.1.2.2.2.1
  rw [same] at one
  simp [Parties.Side.plural,one] at plural


theorem rational {a d} (g : Grounds a) (h : Matches a d)
    (k : Rational.Closed d a.cut a.seen) (p : Person) :
    burden a p = Risk.burden (Rational.base d).origin (Rational.failed d a.cut) p ∧
    check a p = Rational.check d a.cut a.seen p := by
  have div : divide a=some (figures a) := (divide_iff ..).mpr ⟨g,calculated g⟩
  have ok := (Rational.clear _ _ _ k).2.2.1
  have i : ids (Rational.base d).origin=Expense.names a.r := h.nameList
  have f : (Rational.failed d a.cut).failed=a.endOf.openFor := h.failed
  obtain ⟨lost,fin,_⟩ := h.figuresAgree
  constructor
  · apply option_ext
    intro q
    rw [Risk.shares,i,f,fin,burden,div]
    simp only [Option.bind,ite_some_none_eq_some,member,ok,true_and,and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ => eq_comm
  apply option_ext
  intro l
  have r : Rational.repay d a.cut p (figures a).each =
      Rational.repay (book a) a.cut p (figures a).each := by
    have x : Rational.lost d a.cut = Rational.lost (book a) a.cut := lost
    have y : receivedBack d.origin a.cut p=receivedBack (book a).origin a.cut p :=
      h.paid _ _ (by simp [Moment.through])
    rw [Rational.repay,x,y]; rfl
  rw [Rational.due,check,burden,div]
  simp only [Rational.Eligible,k,true_and,h.earlier g,h.face,Rational.count,h.nameList,
    h.payer,h.failed,fin,r,Option.bind,member]
  split
  · rename_i u
    split
    · rename_i m
      simp [u.1,u.2,m.1,m.2,eq_comm]
    · rename_i m
      apply iff_of_false (by simp)
      exact fun w => m ⟨w.1.2.2.1,w.1.2.2.2⟩
  · rename_i bad
    exact iff_of_false (by simp) (fun w => bad ⟨w.1.2.1,w.1.1⟩)




theorem routes {a b : Dossier} (g : Grounds a) (k : Grounds b)
    (h : Matches a (book b)) (time : b.cut=a.cut) :
    divide a=divide b ∧ ∀ p, burden a p=burden b p ∧ check a p=check b p ∧ claim a p=claim b p := by
  have n : Expense.names b.r = Expense.names a.r := h.nameList
  have f : (Expense.duty b.r).face=(Expense.duty a.r).face := h.face
  have x : returned b=returned a := by
    change remitted (book b) b.cut=_
    rw [time,h.received]
  have w : b.endOf.openFor=a.endOf.openFor := h.failed
  have ia : divide a=some (figures a) := (divide_iff ..).mpr ⟨g,calculated g⟩
  have ib : divide b=some (figures b) := (divide_iff ..).mpr ⟨k,calculated k⟩
  have z := calculated k
  have same : figures a=figures b := by
    apply oneSheet (calculated g)
    refine ⟨by rw [z.people,n,w],by rw [z.original,Expense.unit,n,f]; rfl,
      z.lossCount.trans (congrArg List.length n),by rw [←x,z.loss,f],
      z.fraction,z.spread,z.count.trans (congrArg List.length n),by rw [←x,z.total,f]⟩
  have div := ia.trans ((congrArg some same).trans ib.symm)
  refine ⟨div,?_⟩
  intro p
  have bp : burden a p=burden b p := by rw [burden,burden,div]
  have payerEq : b.r.payer=a.r.payer := h.payer
  have eq : prior b p=prior a p := h.earlier g p
  have rp : Rational.repay (book b) b.cut p = Rational.repay (book a) a.cut p := by
    funext q
    rw [time,Rational.repay,Rational.repay,h.figuresAgree.1,h.paid p _ (by simp [Moment.through])]
    rfl
  have ck : check a p=check b p := by rw [check,check,bp,n,f,payerEq,eq,rp]
  exact ⟨bp,ck,by rw [claim,claim,ck]⟩




theorem oldOffset {a : Dossier} {q : Against.Timeline.Inquiry} {own f}
    (g : Grounds a) (t : q.t=a.cut)
    (eq : Against.Timeline.equivalent q own .ordinary=some f)
    (m : Matches a (Against.Timeline.Later.matter f a.endOf))
    (k : Rational.Closed (Against.Timeline.Later.matter f a.endOf) a.cut a.seen) :
    (Against.Timeline.applied q).book.due=0 ∧
    byPerson q.a.via (Against.Timeline.applied q).book.credits=q.a.loan.file.face ∧
    ∀ p, check a p=Against.Timeline.Later.after q own a.endOf a.seen p := by
  obtain ⟨z,init⟩ := k.2.2.1
  have act : f.terms=.ordinary := by
    obtain ⟨_,_,_,_,_,rfl⟩ := (Against.Timeline.representation ..).mp eq
    rfl
  have base : (Rational.base (Against.Timeline.Later.matter f a.endOf)).origin=f := by
    change {f with terms:=.ordinary}=f
    rw [←act]
  rw [base] at init
  have good := Against.Timeline.wholeExpense (q:=q) (own:=own) (c:=a.endOf.fullLedger)
    (u:=.ordinary) (xs:=[]) (z:=z) (Option.bind_eq_some.mpr ⟨f,eq,init⟩)
  refine ⟨good.2.2.1,good.2.2.2.1,?_⟩
  intro p
  rw [Against.Timeline.Later.after,eq,t]
  exact (rational g m k p).2



theorem writeOff_iff {a z u} (h : divide a=some z) (i : z.original.integer=some u) (v) :
    Windup.writeOff (file (book a) a.cut u) .debtor a.cut a.seen a.endOf.noSpecial=some v ↔
    z.gone.integer=some v := by
  obtain ⟨g,k⟩ := (divide_iff ..).mp h
  have ledger := (Rational.amountNeutral (book a) a.cut (Expense.duty a.r).face u).mp g.entries
  have vol : Received (loan (book a) u) a.endOf.closing.when
      (stream (origin a.r) a.cut a.endOf.openFor a.r.internal) (returned a) := by
    rw [←received_iff]
    refine (timely _ _ _ ledger.2.2).trans ?_
    exact exactSum (origin a.r) a.endOf.openFor a.cut a.r.internal
  have entity : a.endOf.closing.entity=a.endOf.openFor :=
    ((facts ..).mp g.order).2.2.2.2.2.2.2.2.1.symm
  have off : Windup.writeOff (file (book a) a.cut u) .debtor a.cut a.seen a.endOf.noSpecial=
      some (u-returned a) :=
    (Windup.ceased ..).mpr ⟨ledger,entity,g.closed,g.ordinaryEnd,_,vol,rfl⟩
  rw [k.original,integer_iff] at i
  have pos : 0<z.gone.count := (conserved h).2.2.2.1
  have base : u*z.gone.count = (Expense.duty a.r).face := by rw [k.lossCount]; exact i.2
  have scaled : (u-returned a)*z.gone.count=z.gone.total := by
    rw [Nat.mul_sub_right_distrib,base,←k.loss,Nat.add_sub_cancel]
  rw [off,Option.some.injEq,integer_iff,←scaled]
  exact ⟨fun e => ⟨pos,by rw [e]⟩,fun m => (Nat.mul_right_cancel pos m.2).symm⟩



theorem supplement_iff {a z u} (h : divide a=some z) (i : z.original.integer=some u) (v) :
    supplement (equalTable (Expense.names a.r) u) a.r.payer (Rational.failed (book a) a.cut)
      = some v ↔ z.increment.integer=some v := by
  obtain ⟨g,k⟩ := (divide_iff ..).mp h
  have found := (dates g).2.1
  have paid := g.ordinary.1.1
  have ok : Frame (Expense.duty a.r) := ((JointDuty.determined_iff ..).mp paid.1).1
  rw [k.original] at i
  obtain ⟨n,pos⟩ := (integer_iff ..).mp i
  change 0<(Expense.names a.r).length at n
  change u*(Expense.names a.r).length=(Expense.duty a.r).face at pos
  have keys := (computed (Expense.names a.r) u).1
  have valid : Many.Distinct ((equalTable (Expense.names a.r) u).map Prod.fst) :=
    by rw [keys]; exact ok.1
  have mem : a.endOf.openFor ∈ (equalTable (Expense.names a.r) u).map Prod.fst :=
    by rw [keys]; exact found
  obtain ⟨_,_,y⟩ := List.mem_map.mp (oneEntry _ _ valid mem)
  have eq : byPerson a.endOf.openFor (equalTable (Expense.names a.r) u)=u :=
    (Prod.mk.inj y).2.symm
  have bound : returned a * (Expense.names a.r).length ≤ u*(Expense.names a.r).length :=
    by rw [pos]; exact g.bound
  have le : returned a≤u :=
    Nat.le_of_not_gt (fun gt => Nat.not_lt_of_ge bound (Nat.mul_lt_mul_of_pos_right gt n))
  have elig : ShareBack.Eligible (equalTable (Expense.names a.r) u) a.r.payer
      (Rational.failed (book a) a.cut) := by
    exact ⟨valid,by rw [keys]; exact paid.2.2.1,mem,Ne.symm (dates g).1,rfl,
      show returned a ≤ byPerson a.endOf.openFor _ from eq.symm ▸ le⟩
  have cnt := k.count
  obtain ⟨_,_,_,_,p,_,len,_⟩ := conserved h
  have size : (equalTable (Expense.names a.r) u).length-1=z.people.length := by
    rw [equalTable,List.length_map]; omega
  have l : z.gone.total=u*(Expense.names a.r).length-returned a*(Expense.names a.r).length := by
    rw [pos,←k.loss,k.lossCount,Nat.add_sub_cancel]
  rw [ShareBack.exact,integer_iff,size]
  change (_ ∧ _ ∧ v*z.people.length + returned a =
    byPerson a.endOf.openFor (equalTable (Expense.names a.r) u)) ↔ _
  have pp : 0 < z.people.length := len ▸ p
  simp only [elig,pp,eq,Nat.mul_pos n pp,true_and,k.fraction,k.lossCount,k.spread,l,Risk.scaled n bound]

theorem integerRows {a z u v} (h : divide a=some z) (i : z.original.integer=some u)
    (e : z.increment.integer=some v) (p : Person) (n : Nat) :
    (p,n) ∈ (survive (equalTable (Expense.names a.r) u) a.r.payer
      (Rational.failed (book a) a.cut)).getD [] ↔
      p ≠ a.r.payer ∧ burden a p=some z.each ∧ n=u+v := by
  have pairs := (conserved h).2.2.1 p
  have m : p ∈ z.people ↔ p ∈ Expense.names a.r ∧ p ≠ a.endOf.openFor := by
    rw [((divide_iff ..).mp h).2.people]
    simp [List.mem_filter]
  have x (j) : (p,j) ∈ equalTable (Expense.names a.r) u ↔ p ∈ Expense.names a.r ∧ j=u := by
    simp only [equalTable,List.mem_map,Prod.mk.injEq]
    exact ⟨fun ⟨_,i,e,j⟩ => ⟨e ▸ i,j.symm⟩,fun ⟨i,b⟩ => ⟨p,i,rfl,b.symm⟩⟩
  rw [ShareBack.recover _ _ _ _ ((supplement_iff h i _).mpr e),←pairs,m]
  change (p≠_ ∧ p≠a.endOf.openFor ∧ _) ↔ _
  simp only [x]
  exact ⟨fun ⟨d,b,_,⟨a,rfl⟩,k⟩ => ⟨d,⟨a,b⟩,k.symm⟩,
    fun ⟨d,⟨a,b⟩,k⟩ => ⟨d,b,_,⟨a,rfl⟩,k.symm⟩⟩

theorem increase {a z u v} (h : divide a=some z) (i : z.original.integer=some u)
    (e : z.increment.integer=some v) : z.each.integer=some (u+v) := by
  have k := ((divide_iff ..).mp h).2
  obtain ⟨_,_,_,_,pos,_,len,total,_⟩ := conserved h
  obtain ⟨nonzero,eq⟩ := (integer_iff ..).mp i
  have unit : z.gone.count=z.original.count := by rw [k.original]; exact k.lossCount
  have common := ((integer_iff ..).mp e).2
  rw [k.fraction,unit,←len] at common
  apply (integer_iff ..).mpr
  refine ⟨pos,Nat.mul_right_cancel nonzero ?_⟩
  rw [←total,←eq,←common,Nat.add_mul,Nat.add_mul]
  rw [Nat.mul_right_comm u,Nat.mul_assoc v,Nat.mul_comm z.each.count z.original.count]







namespace Setoff
open Offset.LocalKey

structure Notice where
  counter : Offset.Claim
  document : Document
  speaker : Against.Speaker
  available : Evidence
  complete : Evidence
  noException : Evidence
  expiry : Offset.Prescription
  limit : Option Moment := none
  bars : List Offset.Stop := []
  accepted : Evidence := .unknown

def pair (a : Dossier) (o : Notice) : Offset.Pair :=
  let loan : Offset.Claim := {
    b:=(Expense.duty a.r).route a.r.payer a.r.holder
    term:=.on a.r.x.c.atDebt.due,expiry:=o.limit,bars:=o.bars}
  match o.speaker with
  | .borrower => ⟨loan,o.counter,o.document.n,none⟩
  | .lender => ⟨o.counter,loan,o.document.n,none⟩

def rule (o : Notice) : Offset.Reading := {expiry:=o.expiry}
def address (i : Index) (w : Document) :=
  match identify i w with
  | .ok _ => true
  | .error _ => false

theorem address_iff (i w) : address i w=true ↔ Identifies i w := by
  cases e : identify i w with
  | ok n => exact iff_of_true (by simp [address,e]) ((Offset.LocalKey.identified ..).mp e).1
  | error _ =>
    apply iff_of_false (by simp [address,e])
    intro h
    have no := (Offset.LocalKey.identified i w (sign i w.n)).mpr ⟨h,rfl⟩
    rw [e] at no
    contradiction

def availableAmount (a : Dossier) (o : Notice) :=
  (Dogma.balance o.counter.b a.r.x.asOf a.r.x.cash).openAmount

def priceInLedger (a : Dossier) (o : Notice) (e : Passive.Step) :=
  match e.what.act with
  | .paid p q kind n => e.time.through a.r.x.asOf &&
      o.counter.b.direct ⟨e.uid,e.deal,e.time,⟨e.what.which,p,q,kind,n⟩⟩
  | _ => false





def destination (a : Dossier) :=
  External.Schedule.addressNow a.r.x a.r.payer a.r.holder

def qualified (a : Dossier) (o : Notice) (n : Nat) :=
  let i := labels (pair a o)
  let t := a.r.x.asOf
  a.r.x.c.scale == 1 && o.available == .yes && o.complete == .yes && o.noException == .yes &&
  o.document.n.what.received == some t && !Active.late a.r.x.c.atDebt a.r.payer a.r.holder t &&
  (a.r.x.effect == .fixed || o.accepted == .yes ||
    destination a == some .choice || destination a == some (.only a.r.holder)) &&
  Trace.ordered a.r.x.cash &&
  a.r.x.cash.all (fun w => w.time.earlier t && w.uid != o.document.n.uid &&
    decide (w.uid ∉ a.r.internal.map Item.uid)) &&
  a.r.internal.all (fun e => !priceInLedger a o e) &&
  address i o.document && Offset.qualifies (rule o) (convert i (pair a o)) t &&
  decide (0<n ∧ n ≤ o.document.n.what.amount ∧ n ≤ availableAmount a o)

def Allowed (a : Dossier) (o : Notice) (n : Nat) :=
  let i := labels (pair a o)
  let t := a.r.x.asOf
  a.r.x.c.scale=1 ∧ o.available=.yes ∧ o.complete=.yes ∧ o.noException=.yes ∧
  o.document.n.what.received=some t ∧ Active.late a.r.x.c.atDebt a.r.payer a.r.holder t=false ∧
  (a.r.x.effect=.fixed ∨ o.accepted=.yes ∨
    destination a=some .choice ∨ destination a=some (.only a.r.holder)) ∧
  Trace.Admissible a.r.x.cash ∧
  (∀ w∈a.r.x.cash, w.time.earlier t=true ∧ w.uid≠o.document.n.uid ∧
    w.uid ∉ a.r.internal.map Item.uid) ∧
  (∀ e∈a.r.internal, priceInLedger a o e=false) ∧
  Identifies i o.document ∧ Offset.Eligible (rule o) (convert i (pair a o)) t ∧
  0<n ∧ n ≤ o.document.n.what.amount ∧ n ≤ availableAmount a o

theorem qualified_iff (a o n) : qualified a o n=true ↔ Allowed a o n := by
  simp only [qualified,Allowed,Bool.and_eq_true,Bool.or_eq_true,or_assoc,Bool.not_eq_true',beq_iff_eq,
    bne_iff_ne,Trace.ordered_iff,List.all_eq_true,decide_eq_true_eq,address_iff,
    Offset.qualifies_iff,and_assoc]



def equivalent (a : Dossier) (o : Notice) (n : Nat) :=
  let r := a.r
  let f := Expense.duty r
  let w : Active.Wire :=
    ⟨o.document.n.uid,f.deal,r.x.asOf,⟨f.key,r.payer,r.holder,f.object,n⟩⟩
  {a with r:={r with x:={r.x with cash:=r.x.cash++[w]}}}

def close (a : Dossier) (o : Notice) : Option Dossier :=
  (External.Schedule.balance a.r.x a.r.payer a.r.holder).bind fun n =>
    let b := equivalent a o n
    if qualified a o n && ready b then some b else none

theorem close_iff (a o b) : close a o=some b ↔
    ∃ n,External.Schedule.balance a.r.x a.r.payer a.r.holder=some n ∧
      Allowed a o n ∧ Grounds b ∧ b=equivalent a o n := by
  simp only [close,Option.bind_eq_some,ite_some_none_eq_some,Bool.and_eq_true,
    qualified_iff,ready_iff,and_assoc]
  exact exists_congr fun n => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨g,e⟩ => ⟨e ▸ g,e.symm⟩,fun ⟨g,e⟩ => ⟨e ▸ g,e.symm⟩⟩

theorem recipient {a o b} (h : close a o=some b)
    (u : a.r.x.effect=.acceptance) (v : o.accepted≠.yes) :
    ∀ z, World a.r.x z → z.address a.r.payer=.choice ∨
      z.address a.r.payer=.only a.r.holder := by
  obtain ⟨_,_,c,_⟩ := (close_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,f,_⟩ := c
  intro z w
  rcases f with f|f|f|f
  · rw [u] at f; contradiction
  · exact (v f).elim
  · obtain ⟨_,_,_,r⟩ := (External.Schedule.addressable ..).mp f
    exact Or.inl (r z w).2.2
  · obtain ⟨_,_,_,r⟩ := (External.Schedule.addressable ..).mp f
    exact Or.inr (r z w).2.2

theorem posting {a o b} (h : close a o=some b) :
    book b = book a ∧ b.receipts=a.receipts ∧
    (∀ p k,External.about a.r.x.c p k=true →
      External.Schedule.balance b.r.x p k=some 0) ∧
    ∃ n x,External.Schedule.balance a.r.x a.r.payer a.r.holder=some n ∧
      Received o.counter.b a.r.x.asOf a.r.x.cash x ∧ 0<n ∧
      n=min n (min o.document.n.what.amount (o.counter.b.units-x)) ∧
      n+x+(availableAmount a o-n)=o.counter.b.units := by
  obtain ⟨n,u,c,g,rfl⟩ := (close_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pos,j,k⟩ := c
  refine ⟨rfl,rfl,fun p l m => ((externalPaid g).2.2.2.2 p l m).1,
    n,volume _ _ _,u,(received_iff ..).mp rfl,pos,?_,?_⟩
  all_goals simp only [availableAmount,Dogma.balance,settle] at k ⊢
  all_goals omega

def after (a : Dossier) (o : Notice) (p : Person) :=
  (close a o).bind (fun b => check b p)

theorem after_iff (a o p l) : after a o p=some l ↔
    ∃ n, External.Schedule.balance a.r.x a.r.payer a.r.holder=some n ∧
      Allowed a o n ∧ Statement (equivalent a o n) p l := by
  simp only [after,Option.bind_eq_some,close_iff,check_iff]
  exact ⟨fun ⟨_,⟨n,e,m,_,rfl⟩,v⟩ => ⟨n,e,m,v⟩,
    fun ⟨n,e,m,v⟩ => ⟨_,⟨n,e,m,v.grounds,rfl⟩,v⟩⟩

theorem compare {a b o x} (h : close a o=some b) (g : Grounds x)
    (m : Matches x (book a)) (t : a.cut=x.cut) :
    divide x=divide b ∧ ∀ p, check x p = after a o p := by
  have eq := h
  obtain ⟨_,_,_,k,rfl⟩ := (close_iff ..).mp h
  obtain ⟨d,s⟩ := routes g k m t
  exact ⟨d,fun p => by rw [after,eq]; exact (s p).2.1⟩

end Setoff
end Dogma.Plural.BurdenSeveral
