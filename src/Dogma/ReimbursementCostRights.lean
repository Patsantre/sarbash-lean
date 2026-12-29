import Dogma.ReimbursementCostInbox



set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

namespace Dogma.Repeat.ReimbursementCost
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open Slice.Resolution.Next (Transfer)

open Inbox.Only (Part Rule total together)
open ReturnToDebtor (claim arose)

structure Sum where
  face : Nat
  remaining : Nat
  overCost : Nat
  deriving Repr, DecidableEq

structure Title where
  debtor : Life.Person
  against : Life.Person
  amount : Option Sum
  deriving Repr, DecidableEq




def title (d : Dossier) (x : View) : Option Title :=
  match x.event.decision with
  | .partialReceipt .. => some ⟨x.debtor,x.creditor,none⟩
  | .due a k n r => some ⟨a,k,some ⟨n,r,n-expense d.book x.event.source⟩⟩
  | _ => none

variable {d : Dossier} {u : Immediate.Answer} {t : Inbox.Result} {x : View}

theorem exact_iff (h : Gives d u t) (m : x ∈ t.items) (a k n r w : Nat) :
    title d x=some ⟨a,k,some ⟨n,r,w⟩⟩ ↔
      claim x d.question.plan.trigger a k n r ∧ w=n-expense d.book x.event.source := by
  obtain ⟨_,_,ts,ok,inT⟩ := (gives_iff ..).mp h
  rw [←Inbox.debtor_iff ok inT m]
  cases e : x.event.decision <;> simp [title,e,eq_comm,and_assoc,and_comm,and_left_comm]
  intro _ _ e _; rw [e]



theorem amount_iff (h : Gives d u t) (m : x ∈ t.items)
    (paid : 0<expense d.book x.event.source) (a k n r w : Nat) :
    title d x=some ⟨a,k,some ⟨n,r,w⟩⟩ ↔
      arose x n d.question.plan.trigger ∧ a=d.terms.original ∧ k=d.terms.creditor ∧
      repaid d x.event.source+r=n ∧ w=n-expense d.book x.event.source := by
  obtain ⟨al,_,v⟩ := money h m
  have p : 0<x.event.received := v.symm ▸ paid
  obtain ⟨ch,reg,z,a1,b1⟩ := rights h m p
  obtain ⟨_,_,deb,cr,_,_,_,_,back⟩ := al
  rw [exact_iff h m]
  simp only [claim,ch,reg,z,a1,b1,true_and,deb,cr,back,and_assoc]



theorem partial_iff (h : Gives d u t) (m : x ∈ t.items)
    (mode : d.question.plan.trigger=.receipt1238) (p cap : Nat) :
    x.event.decision=.partialReceipt p cap ↔
      0<p ∧ p=expense d.book x.event.source ∧ p<cap ∧ cap=x.expense ∧
      repaid d x.event.source=0 := by
  have amt := (money h m).2.2
  have back := (money h m).1.2.2.2.2.2.2.2.2
  obtain ⟨_,_,ok⟩ := (gives_iff ..).mp h
  obtain ⟨z,ys,b,k,v,rfl⟩ := (Inbox.graph ..).mp ok
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,_,eq,ne⟩ := Inbox.determined v j
  let f := a.history
  let g := Hearing.rights d.packet d.question b a
  have pay : f.permitted d.question.plan.election g=true := by
    by_cases y : f.permitted d.question.plan.election g=true
    · exact y
    rw [assess,if_neg y] at eq
    exact False.elim (ne eq.symm)
  change f.file.received=expense d.book (Series.origin a) at amt
  change f.returned=repaid d (Series.origin a) at back
  change a.row.result=.partialReceipt p cap ↔
    0<p ∧ p=expense d.book (Series.origin a) ∧ p<cap ∧ cap=f.e.claim.limit ∧
    repaid d (Series.origin a)=0
  rw [←amt,←back]
  have pos : 0<f.file.received → f.pick d.question.plan.election=some .repeatRegress :=
    fun w => (rights h (List.mem_map.mpr ⟨a,j,rfl⟩) w).1
  change assess f d.question.plan g=a.row.result at eq
  rw [←eq,assess,if_pos pay]
  by_cases zero : f.file.received=0
  · cases way : f.pick d.question.plan.election with
    | none => simp [zero]; split <;> simp <;> omega
    | some y =>
      cases y <;> simp [event,mode,zero] <;> first | omega | (split <;> simp <;> omega)
  have po : 0<f.file.received := Nat.pos_of_ne_zero zero
  have chosen := pos po
  have lim := (ReturnToDebtor.cashOnly f g).mp ((validPayment _ _ _ chosen).mp pay)
  have le := Nat.le_trans (Nat.le_of_eq lim.2.2.1) lim.2.2.2
  rw [chosen]
  by_cases full : f.file.received=f.e.claim.limit
  · have z : event f.e.act f.file d.question.plan.trigger f.e.claim.limit=.ok f.e.claim.limit := by
      rw [mode,event,if_neg zero,if_pos full]
    rw [z]
    simp only
    split <;> simp <;> intro _ e lt r <;> rw [e,full,r] at lt <;> exact False.elim (Nat.lt_irrefl _ lt)
  · have z : event f.e.act f.file d.question.plan.trigger f.e.claim.limit=
        .error (.partialReceipt f.file.received f.e.claim.limit) := by
      rw [mode,event,if_neg zero,if_neg full]
    have lt := Nat.lt_of_le_of_ne le full
    rw [z]
    simp only
    split
    · next w =>
      simp only [Outcome.partialReceipt.injEq]
      exact ⟨fun ⟨a,b⟩ => by subst p cap; exact ⟨po,rfl,lt,rfl,w⟩,
        fun ⟨_,a,_,b,_⟩ => ⟨a.symm,b.symm⟩⟩
    · next w => simp [w]



theorem returned (h : Gives d u t) (m : x ∈ t.items)
    (mode : d.question.plan.trigger=.receipt1238) (p : 0<expense d.book x.event.source) :
    repaid d x.event.source ≤ expense d.book x.event.source ∧
    (expense d.book x.event.source < x.expense → repaid d x.event.source=0) := by
  have amt := (money h m).2.2
  have back := (money h m).1.2.2.2.2.2.2.2.2
  rw [←amt] at p ⊢
  rw [←back]
  have pick := (rights h m p).1
  obtain ⟨_,_,ok⟩ := (gives_iff ..).mp h
  obtain ⟨z,ys,b,k,v,rfl⟩ := (Inbox.graph ..).mp ok
  obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,_,eq,ne⟩ := Inbox.determined v j
  let f := a.history
  change f.pick d.question.plan.election=some .repeatRegress at pick
  change 0<f.file.received at p
  change f.returned≤f.file.received ∧ (f.file.received<f.e.claim.limit → f.returned=0)
  rw [←eq] at ne
  unfold assess at ne
  split at ne
  · rw [pick] at ne
    have nz := Nat.ne_of_gt p
    by_cases full : f.file.received=f.e.claim.limit
    · have r : event f.e.act f.file d.question.plan.trigger f.e.claim.limit=.ok f.e.claim.limit := by
        rw [mode,event,if_neg nz,if_pos full]
      rw [r] at ne
      simp only at ne
      split at ne
      · next le => rw [full]; exact ⟨le,fun x => False.elim (Nat.lt_irrefl _ x)⟩
      · contradiction
    · have r : event f.e.act f.file d.question.plan.trigger f.e.claim.limit=
          .error (.partialReceipt f.file.received f.e.claim.limit) := by
        rw [mode,event,if_neg nz,if_neg full]
      rw [r] at ne
      simp only at ne
      split at ne
      · next e => exact ⟨e ▸ Nat.zero_le _,fun _ => e⟩
      · contradiction
  · contradiction

theorem open_iff (h : Gives d u t) (m : x ∈ t.items)
    (mode : d.question.plan.trigger=.receipt1238) (a k : Nat) :
    title d x=some ⟨a,k,none⟩ ↔ a=d.terms.original ∧ k=d.terms.creditor ∧
      0<expense d.book x.event.source ∧ expense d.book x.event.source<x.expense := by
  obtain ⟨_,_,deb,cr,_⟩ := (money h m).1
  constructor
  · intro z
    cases e : x.event.decision <;> simp [title,e] at z
    next p cap =>
      obtain ⟨l,j⟩ := z
      obtain ⟨q,rfl',k',w,_⟩ := (partial_iff h m mode p cap).mp e
      exact ⟨l.symm.trans deb,j.symm.trans cr,rfl' ▸ q,by rw [←rfl',←w];exact k'⟩
  · rintro ⟨rfl,rfl,p,k⟩
    have e := (partial_iff h m mode _ _).mpr ⟨p,rfl,k,rfl,(returned h m mode p).2 k⟩
    simp [title,e,deb,cr]

theorem receipt_iff (h : Gives d u t) (m : x ∈ t.items)
    (mode : d.question.plan.trigger=.receipt1238) :
    (∃ z, title d x=some z) ↔ 0<expense d.book x.event.source := by
  have v := (money h m).2.2
  constructor
  · rintro ⟨⟨a,k,_|⟨n,r,w⟩⟩,e⟩
    · exact ((open_iff h m mode a k).mp e).2.2.1
    · have g := ((exact_iff h m ..).mp e).1.2.2.2.2.2.1
      rw [mode,arose] at g
      exact v ▸ g.1
  · intro p
    have y : 0<x.event.received := v.symm ▸ p
    obtain ⟨_,_,_,a,b⟩ := rights h m y
    have le : expense d.book x.event.source ≤ x.expense := by rw [←v,a]; exact b
    rcases Nat.eq_or_lt_of_le le with f|k
    · have bal := (returned h m mode p).1
      have e := (amount_iff h m p _ _ x.expense
        (x.expense-repaid d x.event.source) 0).mpr
        ⟨by rw [mode,arose]; exact ⟨y,v.trans f,rfl⟩,rfl,rfl,
          Nat.add_sub_of_le (f ▸ bal),by rw [f,Nat.sub_self]⟩
      exact ⟨_,e⟩
    · exact ⟨_,(open_iff h m mode _ _).mpr ⟨rfl,rfl,p,k⟩⟩



theorem alternatives (h : Gives d u t) (m : x ∈ t.items)
    (p : 0<expense d.book x.event.source) (k : expense d.book x.event.source<x.expense)
    (noBack : repaid d x.event.source=0) :
    let a := d.terms.original
    let c := d.terms.creditor
    let n := expense d.book x.event.source
    (d.question.plan.trigger=.proportional → title d x=some ⟨a,c,some ⟨n,n,0⟩⟩) ∧
    (d.question.plan.trigger=.firstReceipt →
       title d x=some ⟨a,c,some ⟨x.expense,x.expense,x.expense-n⟩⟩ ∧ 0<x.expense-n) ∧
    (d.question.plan.trigger=.fullReceipt → title d x=none) := by
  have v := (money h m).2.2
  have y : 0<x.event.received := v.symm ▸ p
  refine ⟨?_,?_,?_⟩
  · intro mode
    apply (amount_iff h m p ..).mpr
    exact ⟨by rw [mode,arose];exact ⟨y,v.symm⟩,rfl,rfl,by simp [noBack],by simp⟩
  · intro mode
    refine ⟨(amount_iff h m p ..).mpr ?_,Nat.sub_pos_of_lt k⟩
    exact ⟨by rw [mode,arose];exact ⟨y,rfl⟩,rfl,rfl,by simp [noBack],rfl⟩
  · intro mode
    have ne : x.event.received≠x.expense := fun eq => Nat.ne_of_lt k (v.symm.trans eq)
    have pick := (rights h m y).1
    obtain ⟨_,_,ok⟩ := (gives_iff ..).mp h
    obtain ⟨z,ys,b,k',g,rfl⟩ := (Inbox.graph ..).mp ok
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp m
    have det := (Inbox.determined g j).2.2.2.1
    change a.history.pick d.question.plan.election=some .repeatRegress at pick
    change a.history.file.received≠a.history.e.claim.limit at ne
    simp only [title,ReturnToDebtor.view,inspectLine,←det,assess,pick,event,mode,ne,
      and_false,if_false]
    cases e : a.history.permitted d.question.plan.election (Hearing.rights d.packet d.question b a) <;>
      by_cases w : a.history.returned=0 <;> simp [e,w]



theorem together_iff (h : Gives d u t) (v : Rule) (ps : List Part) :
    together v t ps=true ↔ ps≠[] ∧ ∀ p ∈ ps, 0<p.amount ∧ p.what=.restitution ∧
      ∃ x n r w, Inbox.Only.Unique t p.origin x ∧
        title d x=some ⟨p.fromDebtor,p.against,some ⟨n,r,w⟩⟩ ∧ total p.origin ps≤r := by
  obtain ⟨_,_,ts,ok,j⟩ := (gives_iff ..).mp h
  rw [Inbox.Only.together_iff ok j,Inbox.Only.Permitted]
  apply and_congr_right
  intro _
  constructor
  · intro a p m
    obtain ⟨pos,s,x,n,r,k,c,l⟩ := a p m
    exact ⟨pos,s,x,n,r,_,k,(exact_iff h (Inbox.Only.member k).1 ..).mpr ⟨c,rfl⟩,l⟩
  · intro a p m
    obtain ⟨pos,s,x,n,r,w,k,c,l⟩ := a p m
    exact ⟨pos,s,x,n,r,k,((exact_iff h (Inbox.Only.member k).1 ..).mp c).1,l⟩

def bounded (d : Dossier) :=
  d.question.plan.trigger=.receipt1238 ∨ d.question.plan.trigger=.proportional ∨
  d.question.plan.trigger=.fullReceipt

variable {v : Rule} {ps : List Part} {p q : Part}

theorem cap (h : Gives d u t) (yes : together v t ps=true) (m : p ∈ ps) :
    p.what=.restitution ∧ p.fromDebtor=d.terms.original ∧ p.against=d.terms.creditor ∧
    p.amount≤total p.origin ps ∧
    ∃ x, Inbox.Only.Unique t p.origin x ∧ repaid d p.origin+total p.origin ps≤x.expense ∧
      (bounded d → repaid d p.origin+total p.origin ps≤expense d.book p.origin) := by
  obtain ⟨_,s,x,n,r,w,k,c,l⟩ := ((together_iff h v ps).mp yes).2 p m
  obtain ⟨mem,src⟩ := Inbox.Only.member k
  have g := ((exact_iff h mem ..).mp c).1
  obtain ⟨a,b,_,deb,cr⟩ := Inbox.Only.cap _ _ _ _ _ _ g
  obtain ⟨⟨_,_,dx,cx,_,_,_,_,back⟩,_,paid⟩ := money h mem
  rw [back,src] at a
  rw [src] at paid
  refine ⟨s,deb.trans dx,cr.trans cx,Inbox.Only.own m,x,k,by omega,?_⟩
  have time := g.2.2.2.2.2.1
  rintro (mode|mode|mode) <;> rw [mode,arose] at time <;> omega

theorem separateCaps (h : Gives d u t) (yes : together v t ps=true)
    (mp : p ∈ ps) (mq : q ∈ ps) (diff : p.origin≠q.origin) :
    ∃ x y, Inbox.Only.Unique t p.origin x ∧ Inbox.Only.Unique t q.origin y ∧ x≠y ∧
      repaid d p.origin+total p.origin ps≤x.expense ∧
      repaid d q.origin+total q.origin ps≤y.expense ∧
      (bounded d →
        repaid d p.origin+total p.origin ps + (repaid d q.origin+total q.origin ps)
          ≤ expense d.book p.origin + expense d.book q.origin) := by
  obtain ⟨_,_,_,_,x,a,l,b⟩ := cap h yes mp
  obtain ⟨_,_,_,_,y,c,k,e⟩ := cap h yes mq
  refine ⟨x,y,a,c,?_,l,k,fun g => Nat.add_le_add (b g) (e g)⟩
  intro z
  subst y
  exact diff ((Inbox.Only.member a).2.symm.trans (Inbox.Only.member c).2)



structure Position where
  source : EventId
  gross : Money
  charged : Option Money
  deriving Repr, DecidableEq

def position (d : Dossier) (n : EventId) : Position :=
  ⟨n,received n d.book.rows,if documented d then some (expense d.book n) else none⟩

theorem charged_iff (d id n) : (position d id).charged=some n ↔
    Documented d ∧ expense d.book id=n := by
  simp only [position,←documented_iff]; split <;> simp [*]



structure Detail where
  entry : Payment
  assets : List Lot
  authority : List Paper
  assessment : Option (Funding × Money)
  deriving Repr, DecidableEq

def detail (d : Dossier) (r : Payment) : Detail :=
  ⟨r,d.book.lots.filter (fun l => l.id==r.lot),
    d.book.papers.filter (fun p => some p.id==r.authority),
    if documented d=true ∧ r ∈ d.book.rows then some (funding d.book r,debitOf d.book r) else none⟩

theorem assessment_iff (d : Dossier) (r : Payment) (f n) :
    (detail d r).assessment=some (f,n) ↔
      Documented d ∧ r ∈ d.book.rows ∧ funding d.book r=f ∧ debitOf d.book r=n := by
  simp only [detail,←documented_iff,←and_assoc]
  split
  · next h => simp [h.1,h.2]
  · next h => simp [h]

structure Version where
  hearing : Inbox.Result
  titles : List (EventId × Option Title)
  deriving Repr, DecidableEq

def describe (d : Dossier) (t : Inbox.Result) : Version :=
  ⟨t,t.items.map fun x => (x.event.source,title d x)⟩






structure Report where
  original : Dossier
  factual : Integrated.Request
  strictResult : Except Immediate.Fault (List RegisterLine) ×
    Except Immediate.Fault (Immediate.Answer × Except Immediate.Fault (List Inbox.Result))
  entries : List Detail
  accounts : List Position
  attributed : Option (Except Immediate.Fault
    (Immediate.Answer × Except Immediate.Fault (List Version)))

def evaluateAt (d : Dossier) : Report :=
  ⟨d,actual d,Inbox.review (actual d) d.packet d.question,
    d.book.rows.map (detail d),d.question.costs.map (fun k => position d k.source),
    (compareAt d).map fun x => x.map fun p => (p.1,p.2.map (List.map (describe d)))⟩

def review (i : Dossier) : Report := evaluateAt (snapshot i)

theorem detail_iff (i y) : y ∈ (review i).entries ↔
    y.entry ∈ (snapshot i).book.rows ∧ y=detail (snapshot i) y.entry := by
  change y ∈ (snapshot i).book.rows.map (detail (snapshot i)) ↔ _
  rw [List.mem_map]
  exact ⟨fun ⟨r,m,e⟩ => by subst y;exact ⟨m,rfl⟩,fun ⟨m,e⟩ => ⟨_,m,e.symm⟩⟩

theorem costOfEntry {i : Dossier} {y : Detail} (m : y ∈ (review i).entries)
    {f n} (ok : y.assessment=some (f,n)) :
    costToDebtor f y.entry.wire.amount=some n ∧
      (n=0 ↔ f=.gift) ∧ (n=y.entry.wire.amount ↔ own (snapshot i).book y.entry=true) := by
  obtain ⟨j,e⟩ := (detail_iff ..).mp m
  rw [e] at ok
  obtain ⟨v,_,rfl,rfl⟩ := (assessment_iff ..).mp ok
  obtain ⟨a,b,c⟩ := lineCost v.2 j
  exact ⟨a,c,b⟩

theorem future (i : Dossier) (x : More) (h : Future i.packet.asOf x) :
    review (extend i x)=review i := by rw [review,future_snapshot i x h];rfl

theorem public_iff (i u y) :
    (∃ vs, (review i).attributed=some (.ok (u,.ok vs)) ∧ y ∈ vs) ↔
      SameCase (snapshot i) u y.hearing ∧ y=describe (snapshot i) y.hearing := by
  rw [←graph]
  unfold review evaluateAt Gives
  dsimp only
  cases g : compareAt (snapshot i) with
  | none => simp
  | some a =>
    cases a with
    | error => simp [Except.map]
    | ok p =>
      obtain ⟨w,b⟩ := p
      cases b with
      | error => simp [Except.map]
      | ok ts =>
        simp only [Option.map,Except.map,Option.some.injEq,Except.ok.injEq,Prod.mk.injEq]
        constructor
        · rintro ⟨vs,⟨rfl,rfl⟩,m⟩
          obtain ⟨t,j,rfl⟩ := List.mem_map.mp m
          exact ⟨⟨ts,⟨rfl,rfl⟩,j⟩,rfl⟩
        · rintro ⟨⟨rs,⟨rfl,rfl⟩,m⟩,e⟩
          exact ⟨_,⟨rfl,rfl⟩,List.mem_map.mpr ⟨_,m,e.symm⟩⟩



theorem receiptEvidence (h : Gives d u t) (m : x ∈ t.items)
    (mode : d.question.plan.trigger=.receipt1238) :
    (∃ z, title d x=some z) ↔
    ∃ r ∈ d.book.rows, r.wire.source=x.event.source ∧ r.wire.mark ∈ x.event.used ∧
      Purpose d.terms r ∧ ∃ l ∈ d.book.lots, Backed r.debit l ∧
      l.owner=d.terms.original ∧ priorSpend d.book l.id r.time+r.wire.amount≤l.amount ∧
      ((r.wire.payer=d.terms.original ∧ r.authority=none) ∨
       (r.wire.payer≠d.terms.original ∧ ∃ p ∈ d.book.papers, Mandate r l p ∧ p.kind=.instruction)) := by
  obtain ⟨v,_,_⟩ := (gives_iff ..).mp h
  have vf := v.1.2
  have eq := (equal_iff vf x.event.source).mpr fun r q _ => v.2 _ q
  rw [receipt_iff h m mode,eq]
  constructor
  · intro a
    obtain ⟨r,q,k⟩ := hasRow a
    have p := (perRow vf q).1
    obtain ⟨l,j,b,o,g⟩ := (attributable vf q).mp (v.2 r q)
    have md : r.debit ∈ d.book.debits :=
      List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨r,q,rfl⟩)
    obtain ⟨l',w,u,limit⟩ := timedBalance vf.2.2.2.1 md
    have same : l'=l := unique_of_key vf.2.2.2.1.1 w j (u.1.symm.trans b.1)
    subst l'
    rw [p.2.1] at o g
    exact ⟨r,q,k,atMark h q m k.symm,p,l,j,b,o,limit,g⟩
  · rintro ⟨r,q,k,_,p,_⟩
    rw [←k]
    exact Nat.lt_of_lt_of_le p.2.2.2.2.2.2
      (single_le (fun x : Payment => x.wire.source) (fun x => x.wire.amount) q)



theorem filing_iff (h : Gives d u t) (m : x ∈ t.items)
    (mode : d.question.plan.trigger=.filing1239) (a k n r w : Nat) :
    title d x=some ⟨a,k,some ⟨n,r,w⟩⟩ ↔
      x.event.elected=some .repeatRegress ∧ x.event.permitted.regress=true ∧
      x.event.paid≤x.expense ∧ x.event.document=true ∧ n=x.expense ∧
      a=d.terms.original ∧ k=d.terms.creditor ∧ repaid d x.event.source+r=n ∧
      w=n-expense d.book x.event.source := by
  obtain ⟨⟨_,_,deb,cr,_,direct,cash,paid,back⟩,_,_⟩ := money h m
  rw [exact_iff h m,mode]
  have same := cash.trans paid.symm
  simp only [claim,direct,same,true_and,arose,deb,cr,back,and_assoc]
end Dogma.Repeat.ReimbursementCost
