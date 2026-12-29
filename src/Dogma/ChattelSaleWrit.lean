import Dogma.ChattelHandover
import Dogma.ChattelPriorityTests




set_option autoImplicit false
namespace Dogma.Redress.Chattel.Office.Purchase
open Exchange.Batch (Entries seen)
open Price (When date Facts allDue)
open Price.Queue (Circle Suit give give_iff paymentsFor Admissible field)

def before (f : File) (w : Writ) (ys : Entries) (xs : Log) (t : Moment) :=
  (seen ys t).all fun p =>
    p.time.through f.cut && p.uid != w.uid && (known xs t).all fun e => p.uid != e.uid

def Split (f : File) (w : Writ) (ys : Entries) (xs : Log) (t : Moment) :=
  ∀ p∈ys,p.time.through t=true → p.time.through f.cut=true ∧ p.uid≠w.uid ∧
    ∀ e∈xs,e.time.through t=true → p.uid≠e.uid

theorem sheet (f w ys xs t) : before f w ys xs t=true ↔ Split f w ys xs t := by
  simp [before,Split,seen,known,List.all_eq_true,List.mem_filter,and_assoc]




def clear (ss : List Suit) (t : Moment) :=
  ss.all fun u => u.ask.suit.completed.all (fun v => t.earlier v)

def Unclaimed (ss : List Suit) (t : Moment) :=
  ∀ u∈ss,∀ v,u.ask.suit.completed=some v → t.earlier v=true

theorem clear_iff (ss t) : clear ss t=true ↔ Unclaimed ss t := by
  simp only [clear,List.all_eq_true,Unclaimed]
  apply forall_congr'
  intro u
  cases u.ask.suit.completed <;> simp [Option.all]

def serve (r : Circle) (m : When) (k : ProofState) (f : File) (ss : List Suit)
    (ys : Entries) (s : Suit) (w : Writ) (xs : Log) (t : Moment) :=
  if clear ss t && before f w ys xs t then
    process (give r m k f ss ys s) f s.sale.x s.ask w xs t
  else none

theorem sale (r m k f ss ys s w xs t a) :
    serve r m k f ss ys s w xs t=some a ↔
    Unclaimed ss t ∧ Split f w ys xs t ∧ f.cut.through t=true ∧ Award w f s.sale.x w.ground ∧
    give r m k f ss ys s=some w.ground ∧ progress w s.ask.suit (known xs t)=some a := by
  rw [serve,Defects.if_result,Bool.and_eq_true,clear_iff,sheet,review,and_assoc]

theorem full (r m k f ss ys s w xs t) :
    serve r m k f ss ys s w xs t=some .received ↔
    Unclaimed ss t ∧ Split f w ys xs t ∧ f.cut.through t=true ∧ Award w f s.sale.x w.ground ∧
    (Admissible m f ss ys ∧ s∈ss ∧
      Facts m .direct f s.sale .debtor s.ask (paymentsFor ys s) .creation ∧
      Chosen k (field r m f ss ys) s.sale.x w.ground) ∧
    Completed w s.ask.suit (known xs t) := by
  rw [sale,give_iff,receipt]

theorem price (r m k f ss ys s w xs t a)
    (h : serve r m k f ss ys s w xs t=some a)
    (g : s.sale.rule.special≠some true) (q : s.sale.rule.agreed≠some true) :
    ∃ u,s.sale.x.filed=some u ∧
      Received s.sale.price (date m f u) (paymentsFor ys s) s.sale.price.units := by
  have p := (give_iff ..).mp ((sale ..).mp h).2.2.2.2.1
  exact allDue _ _ _ _ _ _ _ _ g q ((Price.grant_iff ..).mpr p.2.2.1)

theorem buyer (r m k f ss ys s w xs t u w' zs d)
    (h : serve r m k f ss ys s w xs t=some .received)
    (p : serve r m k f ss ys u w' zs d=some .received) :
    s.sale.x=u.sale.x ∧ w.obligation=w'.obligation ∧ w.terms=w'.terms ∧
    w.title=w'.title ∧ w.ground=w'.ground := by
  obtain ⟨_,_,_,⟨_,_,_,_,_,a,_,b,c,_⟩,i,_⟩ := (sale ..).mp h
  obtain ⟨_,_,_,⟨_,_,_,_,_,a',_,b',c',_⟩,j,_⟩ := (sale ..).mp p
  obtain ⟨l,z⟩ := Price.Queue.one _ _ _ _ _ _ _ _ _ _ i j
  exact ⟨l,by rw [a,a',l],by rw [b,b',l],by rw [c,c',l],z⟩

theorem inconsistent (r m k f ss ys s w xs t z) (u : Suit) (q : Moment)
    (p : u∈ss) (b : u.ask.suit.completed=some q) (g : q.through t=true) :
    serve r m k f ss ys s w xs t≠some z := by
  intro e
  have j := ((sale ..).mp e).1 u p q b
  simp only [Moment.before_iff,Moment.through_iff] at g j
  omega

end Dogma.Redress.Chattel.Office.Purchase
