import Dogma.InterestShare
import Dogma.InterestTitle
import Dogma.SuretyTotal

set_option autoImplicit false

namespace Dogma.Cession.MovedAccrual

open InterestShare




inductive Remedy where
  | fine (fixed : Nat)
  | interest (rate : Scale)
  deriving DecidableEq, Repr

def Remedy.kind : Remedy → Bundle.Link
  | .fine _ => .penalty
  | .interest _ => .lateInterest

structure Loan where
  file : InterestShare.File
  issued : Moment
  relation : Dogma.Interest.Relation
  rate : Scale
  price : Bundle.Term
  security : Bundle.Term
  liability : Bundle.Term
  guarantor : Person
  securedKey : Key
  cap : Nat
  remedy : Remedy

  attributable : Bool

structure Hearing where
  obstacle : Defence.Obstacle
  submitted : Moment
  asOf : Moment
  proved : Bool := true



def question (h : Hearing) (t : Moment) (k : Defence.Kind) : Query :=
  ⟨.basis,k,h.obstacle,t,t,t,h.submitted,h.asOf,h.proved,none⟩

def link (x : Loan) (k : Bundle.Link) (c : Bundle.Term) (d : Moment)
    (n : Option Nat) : Bundle.Satellite :=
  {term:=c,deal:=x.file.original.b.deal,primaryKey:=x.file.original.b.key,
   holder:=x.file.original.b.creditor,kind:=k,since:=d,amount:=n}



def clauses (x : Loan) : InterestShare.Terms :=
  {fee:=some (link x .creditInterest x.price x.issued none)
   penalty:=match x.remedy with
     | .fine _ => none
     | .interest _ => some (link x .lateInterest x.liability x.issued none)}

def keys (x : Loan) :=
  [x.file.original.b.key,x.price.key,x.security.key,x.liability.key]

def check (x : Loan) :=
  let r := x.file.original
  r.b.basis == .agreement && x.relation.bond == r.b && x.relation.purpose == .loan &&
  Dogma.Interest.liable (Dogma.Interest.title .citation x.relation) &&
  x.issued.through r.terms.due && x.issued.through x.file.move.date &&
  x.file.earlier.all (fun p => x.issued.through p.time) &&
  x.file.later.all (fun p => p.what.1 == InterestShare.Side.sold) &&
  r.terms.interestTerms == some x.price.key && r.terms.security == some x.security.key &&
  Many.distinct (keys x) && x.securedKey == r.b.key &&
  Personal.distinct r.b.debtor r.b.creditor x.guarantor && x.guarantor != x.file.move.next &&
  decide (0 < x.cap ∧ 0 < x.rate.numerator ∧ 0 < x.rate.denominator) &&
  match x.remedy with
  | .fine n => decide (0 < n)
  | .interest s => decide (0 < s.numerator ∧ 0 < s.denominator)

structure Qualified (x : Loan) : Prop where
  contract : x.file.original.b.basis = .agreement
  same : x.relation.bond = x.file.original.b
  loan : x.relation.purpose = .loan
  bearing : Dogma.Interest.Positive .citation x.relation
  byDue : x.issued.through x.file.original.terms.due = true
  issued : x.issued.through x.file.move.date = true
  chronological : ∀ p ∈ x.file.earlier, x.issued.through p.time = true
  single : Single x.file
  price : x.file.original.terms.interestTerms = some x.price.key
  security : x.file.original.terms.security = some x.security.key
  separate : Many.Distinct (keys x)
  covered : x.securedKey = x.file.original.b.key
  third : x.file.original.b.debtor ≠ x.guarantor
  independent : x.file.original.b.creditor ≠ x.guarantor
  different : x.file.original.b.creditor ≠ x.file.original.b.debtor
  outside : x.guarantor ≠ x.file.move.next
  positive : 0 < x.cap ∧ 0 < x.rate.numerator ∧ 0 < x.rate.denominator
  tariff : match x.remedy with
    | .fine n => 0 < n
    | .interest s => 0 < s.numerator ∧ 0 < s.denominator

theorem check_iff (x) : check x = true ↔ Qualified x := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Personal.distinct,
    Dogma.Interest.title_iff,List.all_eq_true,Many.distinct_iff,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,u,v,w,z⟩
    refine ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,⟨u,v,w⟩,?_⟩
    cases r : x.remedy <;> simpa [r] using z
  · intro h
    refine ⟨h.contract,h.same,h.loan,h.bearing,h.byDue,h.issued,h.chronological,h.single,
      h.price,h.security,h.separate,h.covered,h.third,h.independent,h.different,h.outside,
      h.positive.1,h.positive.2.1,h.positive.2.2,?_⟩
    have z := h.tariff
    cases r : x.remedy <;> simpa [r] using z



structure Line where
  key : Key
  kind : Bundle.Link
  payer : Person
  holder : Person
  units : Nat
  deriving Repr, DecidableEq

structure Panel where
  account : Answer
  useFee : Line
  sanction : Line
  cover : Line
  deriving Repr, DecidableEq

def issue (m : Move) (c : Bundle.Term) (k : Bundle.Link) (p : Person) (n : Nat) : Line :=
  ⟨c.key,k,p,if Bundle.take .together c then m.next else m.old,n⟩

def Entitled (m : Move) (c : Bundle.Term) (k : Bundle.Link) (p : Person) (r : Line) :=
  r.key = c.key ∧ r.kind = k ∧ r.payer = p ∧
  ((Bundle.Default .together c ∧ r.holder = m.next) ∨
   (¬Bundle.Default .together c ∧ r.holder = m.old))

theorem issue_iff (m c k p n r) :
    issue m c k p n = r ↔ Entitled m c k p r ∧ r.units = n := by
  cases r
  cases a : Bundle.take .together c <;>
    simp [issue,Entitled,← Bundle.take_iff,a,eq_comm,and_assoc]

def prevented (x : Loan) (h : Hearing) (t : Moment) :=
  blocked x.file (question h t .interest) .sold

def Barrier (x : Loan) (h : Hearing) (t : Moment) :=
  Prevented x.file (question h t .interest) .sold

theorem prevented_iff (x h t) : prevented x h t = true ↔ Barrier x h t :=
  blocked_iff ..

def failed (x : Loan) (h : Hearing) (t : Moment) (n : Nat) :=
  decide (0 < n) && x.file.original.terms.due.earlier t && !prevented x h t

def Breach (x : Loan) (h : Hearing) (t : Moment) (n : Nat) :=
  0 < n ∧ x.file.original.terms.due.earlier t = true ∧ ¬Barrier x h t

theorem failed_iff (x h t n) : failed x h t n = true ↔ Breach x h t n := by
  simp [failed,Breach,Bool.eq_false_iff,prevented_iff,and_assoc]

def priceAt (x : Loan) (h : Hearing) (t : Moment) (n : Nat) :=
  if prevented x h t then some 0 else x.rate.exact n

def Price (x : Loan) (h : Hearing) (t : Moment) (n z : Nat) :=
  (Barrier x h t ∧ z = 0) ∨
  (¬Barrier x h t ∧ 0 < x.rate.denominator ∧ z*x.rate.denominator = n*x.rate.numerator)

theorem price_iff (x h t n z) : priceAt x h t n = some z ↔ Price x h t n z := by
  cases b : prevented x h t <;>
    simp [priceAt,Price,← prevented_iff,b,Scale.exact_iff] <;> omega

def chargeAt (x : Loan) (h : Hearing) (t : Moment) (n : Nat) :=
  if failed x h t n && x.attributable then
    match x.remedy with
    | .fine v => some v
    | .interest s => s.exact n
  else some 0

def Tariff (r : Remedy) (n z : Nat) : Prop :=
  match r with
  | .fine v => z = v
  | .interest s => 0 < s.denominator ∧ z*s.denominator = n*s.numerator

def Liability (x : Loan) (h : Hearing) (t : Moment) (n z : Nat) :=
  (Breach x h t n ∧ x.attributable = true ∧ Tariff x.remedy n z) ∨
  (¬(Breach x h t n ∧ x.attributable = true) ∧ z = 0)

theorem charge_iff (x h t n z) : chargeAt x h t n = some z ↔ Liability x h t n z := by
  cases b : failed x h t n <;> cases a : x.attributable <;> cases r : x.remedy <;>
    simp [chargeAt,Liability,← failed_iff,b,a,r,Tariff,Scale.exact_iff] <;> omega



def callAt (x : Loan) (h : Hearing) (t : Moment) (n u s : Nat) :=
  if failed x h t n then
    min x.cap (Personal.Volume.value ⟨n,u,s,0,0⟩ Personal.Volume.debt)
  else 0

def Callable (x : Loan) (h : Hearing) (t : Moment) (n z : Nat) :=
  (Breach x h t n ∧ z ≤ n ∧ z ≤ x.cap ∧ (z = n ∨ z = x.cap)) ∨
  (¬Breach x h t n ∧ z = 0)

theorem call_iff (x h t n u s z) : callAt x h t n u s = z ↔ Callable x h t n z := by
  have e := (Personal.Volume.whole ⟨n,u,s,0,0⟩).2.1
  cases b : failed x h t n <;> simp [callAt,e,Callable,← failed_iff,b] <;> omega

def bill (x : Loan) (h : Hearing) (t : Moment) (a : Answer) : Option Panel := do
  let n := a.thenBase.total
  let u ← priceAt x h t n
  let s ← chargeAt x h t n
  let m := x.file.move
  return ⟨a,issue m x.price .creditInterest m.debtor u,
    issue m x.liability x.remedy.kind m.debtor s,
    issue m x.security .guaranty x.guarantor (callAt x h t n u s)⟩

def Figures (x : Loan) (h : Hearing) (t : Moment) (z : Panel) :=
  let n := z.account.thenBase.total
  let m := x.file.move
  Price x h t n z.useFee.units ∧ Liability x h t n z.sanction.units ∧
  Callable x h t n z.cover.units ∧
  Entitled m x.price .creditInterest m.debtor z.useFee ∧
  Entitled m x.liability x.remedy.kind m.debtor z.sanction ∧
  Entitled m x.security .guaranty x.guarantor z.cover

theorem bill_iff (x h t a z) :
    bill x h t a = some z ↔ a = z.account ∧ Figures x h t z := by
  cases z with
  | mk b u s c =>
    simp only [bill,bind,Option.bind_eq_some,pure,Option.some.injEq,Panel.mk.injEq,
      price_iff,charge_iff,issue_iff,Figures]
    constructor
    · rintro ⟨v,hv,w,hw,rfl,⟨hu,eu⟩,⟨hs,es⟩,hc,ec⟩
      subst v; subst w
      exact ⟨rfl,hv,hw,(call_iff ..).mp ec.symm,hu,hs,hc⟩
    · rintro ⟨rfl,hv,hw,ec,hu,hs,hc⟩
      exact ⟨_,hv,_,hw,rfl,⟨hu,rfl⟩,⟨hs,rfl⟩,hc,((call_iff ..).mpr ec).symm⟩

def inspectAt (x : Loan) (h : Hearing) (t : Moment) : Option Panel := do
  if !(check x && x.issued.through t) then none else
  let a ← InterestShare.evaluate x.file (clauses x) (question h t .interest)
  if a.share.prior.b.units = 0 then bill x h t a else none

structure Slice (x : Loan) (h : Hearing) (t : Moment) (z : Panel) : Prop where
  qualified : Qualified x
  dated : x.issued.through t = true
  history : PermittedAnswer x.file (clauses x) (question h t .interest) z.account
  whole : z.account.share.prior.b.units = 0
  figures : Figures x h t z

theorem inspect_iff (x h t z) : inspectAt x h t = some z ↔ Slice x h t z := by
  simp only [inspectAt,Bool.not_eq_true',Bool.eq_false_iff,ite_not,guard_some,
    Bool.and_eq_true,check_iff,Option.bind_eq_bind,Option.bind_eq_some,InterestShare.evaluate_iff]
  constructor
  · rintro ⟨⟨q,d⟩,a,hist,r⟩
    split at r
    · next w =>
      obtain ⟨rfl,b⟩ := (bill_iff ..).mp r
      exact ⟨q,d,hist,w,b⟩
    · contradiction
  · intro r
    refine ⟨⟨r.qualified,r.dated⟩,_,r.history,?_⟩
    rw [if_pos r.whole]
    exact (bill_iff ..).mpr ⟨rfl,r.figures⟩

end Dogma.Cession.MovedAccrual
