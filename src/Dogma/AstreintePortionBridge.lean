import Dogma.AstreintePortion
import Dogma.TenderLedger

set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Portion
open Preserve (Matter)
open Cut (Entry Reading past)

theorem facts {w p m r a} (h : run w p m r=some a) :
    Valid w p (past m) (Cut.view r m.t) ∧ status p (past m) (Cut.view r m.t)=a.main ∧
    Cut.accrued (clock (Cut.view r m.t) a.main.capped) m.t=a.accrued ∧
    Cut.Bill (clock (Cut.view r m.t) a.main.capped) m.t (past m).cash a.fee := by
  obtain ⟨v,s,n,j⟩ := (result ..).mp h
  exact ⟨v,(description _ _ _ _ _ v).mpr s,(Cut.formula ..).mpr n,j⟩



theorem completion {w p m r a} (h : run w p m r=some a) (d) :
    a.main.completed=some d ↔ d.through m.t=true ∧ First m.i.debt m.cash m.i.debt.units d := by
  obtain ⟨v,s,_⟩ := facts h
  rw [←s]
  exact firstAtCut _ _ _ _ _ v.rows v.face

theorem collectionAt (p r u t) (k : Moment.through u t=true) :
    Collection p (Cut.view r t) u ↔ Collection p r u := by
  simp only [Collection,←finality,show (Cut.view r t).forceAfter=Cut.untilAt t r.forceAfter from rfl,
    Cut.untilAt,Cut.filtered]
  apply and_congr_right
  intro _
  apply exists_congr
  intro g
  constructor
  · rintro ⟨⟨e,i⟩,f,j⟩
    exact ⟨e,(Cut.sameForce r t g i) ▸ f,j⟩
  · rintro ⟨e,f,j⟩
    have i : g.through t=true := by
      simp only [Moment.through_iff,Moment.before_iff] at k j ⊢
      omega
    exact ⟨⟨e,i⟩,by rw [Cut.sameForce r t g i]; exact f,j⟩


theorem conduct {w p m r a} (h : run w p m r=some a) :
    let live := volume m.i.debt m.t m.cash < m.i.debt.units
    (a.main.completed=none ↔ live) ∧
    (a.main.mayPay=true ↔ r.x.case.date.through m.t=true ∧ live) ∧
    (a.main.mustPay=true ↔ (∃ d,r.effective=some d ∧ d.through m.t=true) ∧ live) ∧
    (a.main.mayCollect=true ↔ Collection p r m.t ∧ live) := by
  obtain ⟨v,s,_⟩ := facts h
  rw [←s]
  have u : volume (past m).i.debt (past m).t (past m).cash=volume m.i.debt m.t m.cash :=
    visibleVolume _ _ _ _ (Cut.reflTime _)
  have j : (past m).t=m.t := rfl
  have k : finalAt (Cut.view r m.t) (past m).t=finalAt r m.t := Cut.sameForce _ _ _ (Cut.reflTime _)
  refine ⟨unfinished _ _ _ _ v.rows v.face,?_,?_,?_⟩
  · simp only [status,u,Bool.and_eq_true,decide_eq_true_eq]; rfl
  · simp only [status,k,u,Bool.and_eq_true,decide_eq_true_eq,finality]; rfl
  · simp only [status,u,Bool.and_eq_true,decide_eq_true_eq,collection_iff,
      show volume (past m).i.debt m.t (past m).cash=volume m.i.debt m.t m.cash from u,j,
      collectionAt _ _ _ _ (Cut.reflTime _)]; rfl

theorem partition (b : Bond) (p : Terms) (r : Record) (xs : Cash) (t : Moment)
    (ok : ∀ e∈xs, Qualifies b e → Classified p r e) :
    volume b t (byMode p xs .voluntary)+volume b t (byMode p xs .enforced)=volume b t xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have j := ih (fun y i => ok y (List.mem_cons_of_mem _ i))
    unfold byMode at j ⊢
    have ve : (some ModeOfReceipt.voluntary == some .enforced) = false := rfl
    have ev : (some ModeOfReceipt.enforced == some .voluntary) = false := rfl
    have nv : (none == some ModeOfReceipt.voluntary) = false := rfl
    have ne : (none == some ModeOfReceipt.enforced) = false := rfl
    cases f : b.direct e with
    | false =>
      cases a : p.mode e with
      | none => simp [List.filter,a,ve,ev,nv,ne,volume,f,j]
      | some m => cases m <;> simp [List.filter,a,ve,ev,nv,ne,volume,f,j]
    | true =>
      rcases (ok e (List.mem_cons_self ..) ((direct_iff ..).mp f)).2 with a|⟨a,_⟩ <;>
        simp [List.filter,a,ve,ev,nv,ne,volume,f] <;> omega

theorem mainAccount {w p m r a} (h : run w p m r=some a) :
    a.main.principal=Dogma.balance m.i.debt m.t m.cash ∧
    a.main.voluntary+a.main.enforced=volume m.i.debt m.t m.cash ∧
    a.main.principal.extra=0 ∧
    a.main.voluntary+a.main.enforced+a.main.principal.openAmount=m.i.debt.units := by
  obtain ⟨v,s,_⟩ := facts h
  rw [←s]
  have u : volume (past m).i.debt (past m).t (past m).cash=volume m.i.debt m.t m.cash :=
    visibleVolume _ _ _ _ (Cut.reflTime _)
  have k := partition _ _ _ _ (past m).t v.parts.1
  have y := v.parts.2
  have j : m.i.debt.units=(past m).i.debt.units := rfl
  simp only [status,Dogma.balance,k,←u,settle,j,true_and]
  constructor <;> omega

theorem forced {w p m r a} (h : run w p m r=some a) (e : Entry) (i : e∈m.cash)
    (k : e.time.through m.t=true) (g : Qualifies m.i.debt e) :
    p.mode e=some .enforced ↔ p.mode e≠some .voluntary ∧ Collection p r e.time := by
  have f := ((facts h).1.parts.1 e ((Cut.seenCash ..).mpr ⟨i,k⟩) g).2
  rw [collectionAt _ _ _ _ k] at f
  rcases f with l|⟨l,v⟩
  · simp [l]
  · simp [l,v]

theorem noDouble {w p m r a} (h : run w p m r=some a) (e f : Entry)
    (i : e∈m.cash) (j : f∈m.cash) (k : e.time.through m.t=true)
    (l : f.time.through m.t=true) (same : e.uid=f.uid) : e=f :=
  Trace.unique_id (facts h).1.rows ((Cut.seenCash ..).mpr ⟨i,k⟩) ((Cut.seenCash ..).mpr ⟨j,l⟩) same

theorem separate {w p m r a} (h : run w p m r=some a) (e : Entry) :
    ¬(Qualifies m.i.debt e ∧ Qualifies (duty r m.t) e) := by
  have f := (facts h).1
  have l : r.x.case.suit.obligation=m.i.debt := f.2.1.1
  rw [←l]
  intro g
  apply Cut.separate _ _ _ e f.2.2.1
  exact ⟨g.1,(direct_iff ..).mp ((direct_iff ..).mpr g.2 : (duty r m.t).direct e=true)⟩


theorem timeCost (r : Record) (d : Option Moment) (t u : Moment) (h : u.through t=true) :
    Cut.accrued (clock (Cut.view r t) d) u=due (Cut.plain r) (Cut.cap u d) := by
  have lim : Cut.limit (clock (Cut.view r t) d) u=Cut.cap u d := rfl
  have same : finalAt (Cut.plain (clock (Cut.view r t) d)) (Cut.cap u d)=
      finalAt (Cut.plain r) (Cut.cap u d) :=
    Cut.sameForce _ _ _ (Cut.leTrans (Cut.capFacts u d).1 h)
  rw [Cut.accrued,lim]
  simp only [due,periods,same]
  rfl

theorem volumeFace (b : Bond) (v : Nat) (xs : Cash) (t : Moment) :
    volume {b with units:=v} t xs=volume b t xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp only [volume,ih]; rfl

theorem judicial {w p m r a} (h : run w p m r=some a) :
    a.accrued=due (Cut.plain r) (Cut.cap m.t a.main.capped) ∧
    a.fee.credited=volume (duty r m.t) m.t m.cash ∧
    a.fee.openAmount+a.fee.credited=a.accrued ∧ a.fee.extra=0 := by
  obtain ⟨_,_,n,b⟩ := facts h
  obtain ⟨i,j,k⟩ := Cut.credited _ _ _ _ b
  refine ⟨n.symm.trans (timeCost _ _ _ _ (Cut.reflTime _)),i.trans ?_,j.trans n,k⟩
  exact (volumeFace (duty r m.t) _ (past m).cash m.t).trans (visibleVolume _ _ _ _ (Cut.reflTime _))

theorem noAdvance {w p m r a} (h : run w p m r=some a) (e : Entry)
    (i : e∈m.cash) (k : e.time.through m.t=true) (g : Qualifies (duty r m.t) e) :
    volume (duty r m.t) e.time m.cash ≤ due (Cut.plain r) (Cut.cap e.time a.main.capped) := by
  have z := Cut.noAdvance _ _ _ _ _ (facts h).2.2.2 ((Cut.seenCash ..).mpr ⟨i,k⟩)
    ((direct_iff ..).mp ((direct_iff ..).mpr g : (duty r m.t).direct e=true))
  rw [timeCost _ _ _ _ k] at z
  rw [←visibleVolume _ _ _ _ k]
  rw [←volumeFace _ (Cut.accrued (clock (Cut.view r m.t) a.main.capped) m.t)]
  exact z

theorem frozen {w p m r a} (h : run w p m r=some a) (rule : p.basis=.full)
    (d : Moment) (paid : a.main.completed=some d) :
    a.main.mustPay=false ∧ a.accrued=due (Cut.plain r) d ∧
    a.fee.openAmount+a.fee.credited=due (Cut.plain r) d := by
  have time := (completion h d).mp paid
  have c : a.main.capped=some d := by
    rw [←(facts h).2.1] at paid ⊢
    simpa only [status,target,rule] using paid
  have y := judicial h
  have cost : a.accrued=due (Cut.plain r) d := by
    rw [y.1,c]
    simp [Cut.cap,Cut.untilAt,Option.filter,time.1]
  refine ⟨?_,cost,y.2.2.1.trans cost⟩
  rw [←Bool.not_eq_true,(conduct h).2.2.1]
  exact fun e => by have g := (conduct h).1.mpr e.2; simp [paid] at g


theorem obligation {w p m r a} (h : run w p m r=some a) (d : a.main.mustPay=true) :
    a.main.mayPay=true ∧ 0<a.main.principal.openAmount ∧ a.main.completed=none := by
  have l := ((conduct h).2.2.1.mp d).2
  have date : r.x.case.date.through m.t=true := (facts h).1.2.1.2.2.2.1
  refine ⟨(conduct h).2.1.mpr ⟨date,l⟩,?_,(conduct h).1.mpr l⟩
  rw [(mainAccount h).1]
  simp only [Dogma.balance,settle]
  exact Nat.sub_pos_of_lt l



theorem authority {w p m r a} (h : run w p m r=some a) :
    let s := (Cut.view r m.t).x.case.suit
    Eligible w.policy s r.x.case.date ∧ accepts w.policy s r.x.case.date .force=false ∧
    (0<r.award → w.moneyFee=true ∧ Applies (Cut.view r m.t).x.case ∧
      r.x.case.route=.creditor m.i.debt.creditor) := by
  have v := (facts h).1
  obtain ⟨i,j,l⟩ := Cut.permitted _ _ _ v.2.2.1
  refine ⟨i,j,?_⟩
  intro g
  obtain ⟨k,f⟩ := l g
  have e := v.2.1.1
  refine ⟨f (by rw [e]; exact (Foreign.money_iff ..).mpr v.2.2.2.1),k,?_⟩
  have route := k.2.1
  rw [e] at route
  exact route

theorem collectionDuty {w p m r a} (h : run w p m r=some a) (k : a.main.mayCollect=true) :
    a.main.mustPay=true ∧ a.main.mayPay=true := by
  obtain ⟨⟨_,g,_,⟨d,e,i⟩,f⟩,u⟩ := (conduct h).2.2.2.mp k
  have j : g.through m.t=true := by simp [Moment.through,f]
  have y := (conduct h).2.2.1.mpr ⟨⟨d,e,Cut.leTrans i j⟩,u⟩
  exact ⟨y,(obligation h y).1⟩

theorem whollyVoluntary {w p m r a} (h : run w p m r=some a) :
    a.main.voluntary=m.i.debt.units ↔
      (∃ d, a.main.completed=some d) ∧ a.main.enforced=0 := by
  obtain ⟨_,k,_,u⟩ := mainAccount h
  have live := (conduct h).1
  cases z : a.main.completed <;> simp [z] at live ⊢ <;> omega



theorem noReplay {w p m r a} (h : run w p m r=some a) (xs ys : Cash) (e f : Entry)
    (k : (past m).cash=xs ++ e :: ys) (i : f∈ys) : e.uid≠f.uid := by
  have o := (facts h).1.rows
  rw [k] at o
  have dropPrefix (left right : Cash) (g : Trace.Admissible (left ++ right)) :
      Trace.Admissible right := by
    induction left with
    | nil => exact g
    | cons _ _ ih => cases g with | cons _ _ rest _ => exact ih rest
  cases dropPrefix _ _ o with
  | cons _ _ _ sep => exact (sep f i).1



theorem laterCut {w p m r a} (h : run w p m r=some a) (rule : p.basis=.full)
    {b d u} (paid : a.main.completed=some d) (le : m.t.through u=true)
    (next : run w p {m with t:=u} r=some b) :
    b.main.completed=some d ∧ b.accrued=a.accrued ∧
    b.fee.openAmount+b.fee.credited=a.accrued := by
  obtain ⟨j,f⟩ := (completion h d).mp paid
  have k := (completion next d).mpr ⟨Cut.leTrans j le,f⟩
  have y := (frozen h rule d paid).2.1
  obtain ⟨_,g,t⟩ := frozen next rule d k
  exact ⟨k,g.trans y.symm,t.trans y.symm⟩



theorem oldRejects (w : Reading) (m : Matter) (r : Record) (e : Entry)
    (i : e∈m.cash) (t : e.time.through m.t=true) (k : Qualifies m.i.debt e)
    (n : e.what.units<m.i.debt.units) : Cut.run w m r=none := by
  cases g : Cut.run w m r with
  | none => rfl
  | some v =>
    obtain ⟨s,z⟩ := v
    obtain ⟨a,q,b,_⟩ := (Cut.result ..).mp g
    have x := Cut.complete _ _ _ e b.1 (.inr (.inr ⟨(Cut.seenCash ..).mpr ⟨i,t⟩,k⟩))
    exact (Nat.ne_of_lt n x.2.1).elim

theorem oldVoluntary (w r t a b k n)
    (h : Cut.examine w r t=some (a,b,some k,n))
    (money : Foreign.money r.x.case.suit.obligation.object=true) :
    k=.voluntary ∧ ∃ y,r.delivered=some y ∧ y.e.time.through t=true ∧
       Qualifies r.x.case.suit.obligation y.e ∧ y.e.what.units=r.x.case.suit.obligation.units := by
  obtain ⟨u,g⟩ := (Foreign.money_iff ..).mp money
  exact Cut.voluntary _ _ _ _ _ _ _ h (by rw [g]; rfl)

namespace Archive
open Revision




def wire (e : Entry) : Life.Event :=
  Foundations.toLedger ⟨e.uid,e.what.forKey,e.time,
    ⟨e.what.giver,e.what.recipient,e.what.giver,e.what.units⟩⟩

def rows (m : Matter) := ((past m).cash.filter m.i.debt.direct).map wire

theorem row_iff (m : Matter) (x : Life.Event) :
    x∈rows m ↔ ∃ e∈m.cash, e.time.through m.t=true ∧ Qualifies m.i.debt e ∧ wire e=x := by
  simp only [rows,List.mem_map,List.mem_filter,Cut.seenCash,direct_iff,and_assoc]

structure Opened where
  id : Key
  time : Moment

def opening (o : Opened) (m : Matter) : Life.Event :=
  ⟨o.id,m.i.debt.key,o.time.day,o.time.pos,.opened⟩

def same (q : Integrated.Request) (z : Integrated.Report) (o : Opened) (m : Matter) (r : Record) :=
  let a := q.input.story.raw
  let b := m.i.debt
  a.terms.debt==b.key && a.terms.creditor==b.creditor && a.terms.original==b.debtor &&
  a.terms.principal==b.units && a.asOf==m.t.day && o.time.through m.deadline &&
  o.id != r.x.case.number && (past m).cash.all (fun e => e.uid != o.id && e.time != o.time) &&
  z.history == opening o m :: rows m

def Same (q : Integrated.Request) (z : Integrated.Report) (o : Opened) (m : Matter) (r : Record) :=
  let a := q.input.story.raw
  let b := m.i.debt
  a.terms.debt=b.key ∧ a.terms.creditor=b.creditor ∧ a.terms.original=b.debtor ∧
  a.terms.principal=b.units ∧ a.asOf=m.t.day ∧ o.time.through m.deadline=true ∧
  o.id≠r.x.case.number ∧ (∀ e∈(past m).cash,e.uid≠o.id ∧ e.time≠o.time) ∧
  z.history = opening o m :: rows m

theorem same_iff (q z o m r) : same q z o m r=true ↔ Same q z o m r := by
  simp [same,Same,List.all_eq_true,and_assoc]



def applyTo (q : Integrated.Request) (o : Opened) (w : Reading) (p : Terms) (m : Matter) (r : Record) :=
  (Integrated.evaluate q Integrated.strict).map fun z =>
    (z, if same q z o m r then run w p m r else none)

theorem linked (q o w p m r z a) :
    applyTo q o w p m r=.ok (z,some a) ↔
    Integrated.Recorded q z ∧ z.passes Integrated.strict=true ∧ Same q z o m r ∧
      ReadingAt w p (past m) (Cut.view r m.t) a := by
  rw [←and_assoc,←Integrated.graph,←same_iff,←result]
  cases ev : Integrated.evaluate q Integrated.strict with
  | error e => simp [applyTo,ev,Except.map]
  | ok b =>
    simp only [applyTo,ev,Except.map,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,h⟩
      split at h
      · next g => exact ⟨rfl,g,h⟩
      · contradiction
    · rintro ⟨rfl,g,h⟩
      exact ⟨rfl,by rw [if_pos g,h]⟩

theorem originalPayments {q o w p m r z a} (h : applyTo q o w p m r=.ok (z,some a))
    (x : Item Foundations.Remittance) :
    x ∈ Foundations.money z.history ↔ ∃ e∈m.cash,
      e.time.through m.t=true ∧ Qualifies m.i.debt e ∧ wire e=Foundations.toLedger x := by
  have l := ((linked ..).mp h).2.2.1
  rw [Foundations.money_history,l.2.2.2.2.2.2.2.2,List.mem_cons,row_iff]
  exact or_iff_right (by simp [Foundations.toLedger,opening])

end Archive
end Dogma.Redress.Nature.Choice.Act.Portion
