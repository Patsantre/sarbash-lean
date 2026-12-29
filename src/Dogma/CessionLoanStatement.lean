import Dogma.CessionLoanTests



set_option autoImplicit false
namespace Dogma.Cession.Exchange.Bank

structure Statement where
  right : Right
  entries : Entries
  complete : Option Moment
  deriving Repr, DecidableEq

def empty (x : File) (s : Statement) (t seen : Moment) :=
  s.right==x.right && s.complete.any (fun r => t.through r && r.through seen) &&
    !(s.entries.any (fun e => e.deal==x.right.b.deal && e.what.forKey==x.right.b.key &&
       e.time.through t && decide (0<e.what.units)))

theorem empty_iff (x s t seen) : empty x s t seen=true ↔
    s.right=x.right ∧ (∃ r, s.complete=some r ∧ t.through r=true ∧ r.through seen=true) ∧
      ∀ e∈s.entries, e.deal=x.right.b.deal → e.what.forKey=x.right.b.key →
        e.time.through t=true → e.what.units=0 := by
  cases h : s.complete <;> simp [empty,h,Option.any,List.any_eq_true,and_assoc,and_imp]
  intros;rw [←Bool.not_eq_true];simp [List.any_eq_true,and_imp]

def reconcile (x : File) (s : Statement) (c : Credit) (t : Moment) (ps : Entries) :=
  let live := s.entries.filter (fun e => e.time.through t)
  Many.distinct (live.map Item.uid) && live.all fun e =>
    e.uid != x.m.id && c.loan.terms.toList.all (fun u => e.uid != u.uid) &&
    (c.loan.issue::c.receipt::ps).all (fun w => e.uid != w.uid || e==w)

theorem same (x s c t ps) :
    reconcile x s c t ps=true ↔
      Many.Distinct ((s.entries.filter (fun e => e.time.through t)).map Item.uid) ∧
      ∀ e∈s.entries, e.time.through t=true →
        e.uid≠x.m.id ∧ (∀ u∈c.loan.terms.toList,e.uid≠u.uid) ∧
        ∀ w∈(c.loan.issue::c.receipt::ps), e.uid=w.uid → e=w := by
  have agree (e w : Item Delivery) : (e.uid != w.uid || e==w)=true ↔
      (e.uid=w.uid → e=w) := by
    by_cases h : e.uid=w.uid <;> simp [h]
  simp only [reconcile,Many.distinct_iff,List.all_eq_true,List.mem_filter,
    Bool.and_eq_true,bne_iff_ne,agree,and_imp,and_assoc]

def prices (x : File) (s : Statement) (t : Moment) (ps : Entries) :=
  s.entries.all fun e =>
    !(e.deal==x.contract && e.what.forKey==x.priceKey && e.time.through t &&
      decide (0<e.what.units)) || decide (e∈ps)

theorem present (x s t ps) :
    prices x s t ps=true ↔
      ∀ e∈s.entries, e.deal=x.contract → e.what.forKey=x.priceKey →
        e.time.through t=true → 0<e.what.units → e∈ps := by
  have ok (e : Item Delivery) :
      (!(e.deal==x.contract && e.what.forKey==x.priceKey && e.time.through t &&
        decide (0<e.what.units)) || decide (e∈ps))=true ↔
      (e.deal=x.contract → e.what.forKey=x.priceKey → e.time.through t=true →
        0<e.what.units → e∈ps) := by
    by_cases a : e.deal=x.contract
    · by_cases b : e.what.forKey=x.priceKey
      · cases c : e.time.through t <;> cases d : e.what.units <;> simp [a,b,c,d]
      simp [b]
    simp [a]
  simp only [prices,List.all_eq_true,ok]

def costs (x : File) (u : Review) (c : Credit) (n : Need)
    (t seen : Moment) (ps : Entries) (v : Return.Test) (s : Statement) :=
  if empty x s t seen && reconcile x s c t ps && prices x s t ps then recover x u c n t seen ps v else none

theorem recorded (x u c n t seen ps v s z) : costs x u c n t seen ps v s=some z ↔
    empty x s t seen=true ∧ reconcile x s c t ps=true ∧ prices x s t ps=true ∧ recover x u c n t seen ps v=some z := by
  cases h : empty x s t seen <;> cases k : reconcile x s c t ps <;>
    cases g : prices x s t ps <;> simp [costs,h,k,g]

theorem positive {x u c n t seen ps v s z} (ok : costs x u c n t seen ps v s=some z) :
    x.right.b.conduct=.doAct ∧ ∀ e∈s.entries, e.time.through t=true →
    ∀ w∈(c.loan.issue::c.receipt::ps), e.uid=w.uid → e=w := by
  obtain ⟨_,a,_,b⟩ := (recorded ..).mp ok
  obtain ⟨p,m⟩ := ((result ..).mp b).1
  have g := (money_iff ..).mp m
  refine ⟨?_,fun e i d => (((same ..).mp a).2 e i d).2.2⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,k⟩ := g
  exact k

theorem clear {x u c n t seen ps v s r d}
    (h : costs x u c n t seen ps v s=some (.invalid (.due r d))) :
    r=paid x t ps ∧ n.included≤r ∧ d+n.included+n.anyway=c.receipt.what.units ∧
    (∀ e∈s.entries, e.deal=x.right.b.deal → e.what.forKey=x.right.b.key →
      e.time.through t=true → e.what.units=0) := by
  obtain ⟨a,_,_,b⟩ := (recorded ..).mp h
  obtain ⟨p,q,w,_⟩ := amount b
  exact ⟨p,q,w,((empty_iff ..).mp a).2.2⟩

namespace Tests
open Exchange.Trials (defect payIn)
def delivered : Item Delivery := ⟨86,17,⟨20,1⟩,⟨7,2,6,.money 1,20⟩⟩
def fileAt (xs : Entries) (last := some (Moment.mk 22 1)) :=
  costs item defect credit (facts 2 1) ⟨22,1⟩ ⟨23,2⟩ [payIn 80] .list ⟨item.right,xs,last⟩

theorem complete :
    fileAt []=some (.invalid (.due 80 2)) ∧ fileAt [payIn 80]=fileAt [] ∧
    fileAt [] none=none ∧ fileAt [] (some ⟨22,0⟩)=none ∧
    fileAt [] (some ⟨23,3⟩)=none ∧ fileAt [delivered]=none ∧
    fileAt [{delivered with time:=⟨22,2⟩}]=fileAt [] ∧
    fileAt [{delivered with deal:=18}]=fileAt [] := by
  repeat' first | apply And.intro | rfl
def refrain := {item with right:={item.right with b:={item.right.b with conduct:=.abstain}}}
theorem singleLedger :
    costs refrain defect credit (facts 0 0) ⟨22,1⟩ ⟨23,2⟩ [payIn 80] .list
      ⟨refrain.right,[],some ⟨22,1⟩⟩=none ∧
    fileAt [payIn 79]=none ∧ fileAt [payIn 80,payIn 80]=none ∧
    fileAt [payIn 80,loan.issue,fee]=some (.invalid (.due 80 2)) ∧
    fileAt [{payIn 80 with time:=⟨8,1⟩}]=none ∧
    fileAt [{payIn 80 with uid:=81}]=none ∧ fileAt [{payIn 80 with uid:=item.m.id}]=none ∧
    fileAt [{loan.issue with deal:=99}]=none ∧
    fileAt [{fee with what:={fee.what with units:=4}}]=none ∧
    fileAt [{payIn 79 with time:=⟨23,1⟩}]=fileAt [] := by
  repeat' first | apply And.intro | rfl
def second := {payIn 1 with uid:=72,time:=⟨9,2⟩}
def price (ps : Entries) (other := second) :=
  costs item defect credit (facts 0 0) ⟨22,1⟩ ⟨23,2⟩ ps .list
    ⟨item.right,[payIn 79,other],some ⟨22,1⟩⟩

theorem allKnown :
    price [payIn 79,second]=some (.invalid (.due 80 5)) ∧ price [payIn 79]=none ∧
    price []=none ∧ price [second]=none ∧ price [second,payIn 79]=none ∧
    price [payIn 79] {second with time:=⟨22,2⟩}=some (.invalid (.due 79 5)) ∧
    price [payIn 79] {second with deal:=24}=some (.invalid (.due 79 5)) ∧
    price [payIn 79] {second with what:={second.what with forKey:=26}}=
      some (.invalid (.due 79 5)) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Cession.Exchange.Bank
