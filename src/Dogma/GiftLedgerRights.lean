import Dogma.GiftLedgerPlan

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
namespace Dogma.Repeat.GiftLedger
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison received expense Documented Ready Title countBy)
open ReturnBeforeExpense (Version Note table back journal basis right)

variable {d : Dossier} {f : Facts} {ns : List Note} {w : Version} {x : ReturnToDebtor.View}



theorem coverage (d : Dossier) (f : Facts) (j : EventId) :
    now d f j ≤ expense d.book j ∧
    expense d.book j ≤ received j (routing d f).book.rows ∧
    received j (routing d f).book.rows ≤ received j d.book.rows := by
  refine ⟨charge_le ..,?_⟩
  simp only [expense,received,routing]
  induction d.book.rows with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons r rs ih =>
    obtain ⟨a,b⟩ := ih
    rw [List.filter_cons]
    by_cases e : r.wire.source=j <;> cases p : ReimbursementCost.own d.book r <;>
      cases q : f.gift r.wire.id <;>
      simp [booked,p,q,countBy,ReimbursementCost.debitOf,e] at a b ⊢ <;> omega

theorem journal_once (h : Law d f ns w) {r : ReimbursementCost.Payment}
    (m : r ∈ d.book.rows) :
    (journal d).filter (fun e => e.id==r.wire.id)=[r.actual] ∧
    ∃ x ∈ (table d w).items, x.event.source=r.wire.source ∧
      (r.wire.mark ∈ x.event.used ↔ booked f d.book r=true) := by
  have p : r.actual ∈ journal d := by
    apply (DerivedReturn.weave_mem ..).mpr
    exact Or.inl (List.mem_append_of_mem_right _
      (List.mem_map.mpr ⟨r,m,rfl⟩))
  exact ⟨h.1.1.2.2.1 _ p,h.2.1.2.2 _ m⟩

theorem funds (h : Law d f ns w) (m : x ∈ (table d w).items) :
    x.debtor=d.terms.original ∧ x.creditor=d.terms.creditor ∧
    x.event.received=received x.event.source (routing d f).book.rows ∧
    x.direct=0 ∧ x.event.received=x.event.paid ∧
    now d f x.event.source ≤ x.event.received ∧
    (∀ k, k ∈ x.event.used ↔ ∃ r ∈ d.book.rows, booked f d.book r=true ∧
      r.wire.source=x.event.source ∧ r.wire.mark=k) := by
  obtain ⟨_,_,a,b,marks,z,rc,paid,_⟩ := h.2.1.2.1.2.2.2.1 _ m
  have e := coverage d f x.event.source
  refine ⟨a,b,rc,z,rc.trans paid.symm,Nat.le_trans (Nat.le_trans e.1 e.2.1) (Nat.le_of_eq rc.symm),?_⟩
  intro k
  rw [marks]
  simp only [ReimbursementCost.marks,basis,routing,List.mem_map,List.mem_filter,
    beq_iff_eq,and_assoc]



theorem paid_path (h : Law d f ns w) (m : x ∈ (table d w).items)
    (pos : 0<now d f x.event.source) :
    x.event.elected=some .repeatRegress ∧ x.event.permitted.regress=true ∧
    x.event.paid≤x.expense := by
  obtain ⟨_,_,rc,_,_,le,marks⟩ := funds h m
  have gt := Nat.lt_of_lt_of_le pos le
  rw [rc] at gt
  obtain ⟨r,j,key⟩ := ReimbursementCost.hasRow gt
  obtain ⟨orig,b⟩ := List.mem_filter.mp j
  have used := (marks r.wire.mark).mpr ⟨r,orig,b,key,rfl⟩
  have path : r.wire.mark.path=.repeatRegress :=
    (ReimbursementCost.perRow h.1.1.1.2 orig).1.2.2.2.1
  obtain ⟨z,π,ok,_⟩ := one_plan h
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,ev,_,_,_,_,_,_,_,_,all⟩ := Inbox.sameBook ok
  obtain ⟨_,_,_,link⟩ := all a ma
  have u : r.wire.mark ∈ a.history.actual.payments := used
  have pick := bindingPayment _ d.question.plan.election _
    (Pair.actual _ _ _ _ (Integrated.graph.mp ev).1 link _ u).2.1 u
  rw [path] at pick
  obtain ⟨_,_,_,eq,ne⟩ := Inbox.determined ok ma
  have pass : a.history.permitted d.question.plan.election (right d w a)=true := by
    by_cases yes : a.history.permitted d.question.plan.election (right d w a)=true
    · exact yes
    · change assess a.history d.question.plan (right d w a)=_ at eq
      rw [assess,if_neg yes] at eq
      exact False.elim (ne eq.symm)
  obtain ⟨p,_,_,bound⟩ := (ReturnToDebtor.cashOnly ..).mp ((validPayment _ _ _ pick).mp pass)
  exact ⟨pick,p,bound⟩

def title (d : Dossier) (f : Facts) (x : ReturnToDebtor.View) : Option Title :=
  let j := x.event.source
  let c := now d f j
  match amount d f x with
  | some n => some ⟨x.debtor,x.creditor,some ⟨n,n-back d j,n-c⟩⟩
  | none =>
    if d.question.plan.trigger=.receipt1238 ∧ 0<c ∧ c<x.expense then
      some ⟨x.debtor,x.creditor,none⟩
    else none

theorem due_iff (h : Law d f ns w) (m : x ∈ (table d w).items) (a k n l risk : Nat) :
    title d f x=some ⟨a,k,some ⟨n,l,risk⟩⟩ ↔
    Award d f x a k n l ∧ risk=n-now d f x.event.source := by
  have safe := (limit_iff ..).mpr (h.2.2.2 x m)
  rw [limit,decide_eq_true_eq] at safe
  rw [amount_iff]
  cases e : amount d f x with
  | none =>
    simp only [title,e]
    split <;> simp
  | some v =>
    rw [e] at safe
    change back d x.event.source ≤ v at safe
    simp only [title,e,Option.some.injEq,Title.mk.injEq,ReimbursementCost.Sum.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact ⟨⟨rfl,rfl,rfl,Nat.add_sub_of_le safe⟩,rfl⟩
    · rintro ⟨⟨rfl,rfl,rfl,b⟩,rfl⟩
      exact ⟨rfl,rfl,rfl,by omega,rfl⟩

theorem open_iff (h : Law d f ns w) (m : x ∈ (table d w).items) (a k : Nat) :
    title d f x=some ⟨a,k,none⟩ ↔
    d.question.plan.trigger=.receipt1238 ∧ 0<now d f x.event.source ∧
    now d f x.event.source<x.expense ∧ a=d.terms.original ∧ k=d.terms.creditor := by
  obtain ⟨da,ck,_⟩ := funds h m
  constructor
  · intro t
    unfold title at t
    dsimp only at t
    split at t
    · cases t
    · split at t
      · next c => cases t; exact ⟨c.1,c.2.1,c.2.2,da,ck⟩
      · contradiction
  · rintro ⟨v,p,lt,rfl,rfl⟩
    have z : amount d f x=none := by
      unfold amount
      split <;> simp [ceiling,v,Nat.ne_of_lt lt]
    simp [title,z,da,ck,v,p,lt]

theorem receipt_iff (h : Law d f ns w) (m : x ∈ (table d w).items)
    (mode : d.question.plan.trigger=.receipt1238) (a k n l risk : Nat) :
    title d f x=some ⟨a,k,some ⟨n,l,risk⟩⟩ ↔
    0<now d f x.event.source ∧ now d f x.event.source=x.expense ∧
    a=d.terms.original ∧ k=d.terms.creditor ∧ n=x.expense ∧
    back d x.event.source+l=n ∧ risk=0 := by
  obtain ⟨da,ck,_,direct,cash,_⟩ := funds h m
  rw [due_iff h m,Award,mode,Triggered]
  constructor
  · rintro ⟨⟨_,_,_,_,_,⟨p,z,u⟩,i,j,b⟩,r⟩
    exact ⟨p,z,i.trans da,j.trans ck,u,b,by omega⟩
  · rintro ⟨p,z,i,j,u,b,rfl⟩
    obtain ⟨pick,reg,le⟩ := paid_path h m p
    exact ⟨⟨pick,reg,direct,cash,le,⟨p,z,u⟩,i.trans da.symm,j.trans ck.symm,b⟩,by omega⟩

theorem proportional_iff (h : Law d f ns w) (m : x ∈ (table d w).items)
    (mode : d.question.plan.trigger=.proportional) (a k n l risk : Nat) :
    title d f x=some ⟨a,k,some ⟨n,l,risk⟩⟩ ↔
    0<now d f x.event.source ∧ a=d.terms.original ∧ k=d.terms.creditor ∧
    n=now d f x.event.source ∧ back d x.event.source+l=n ∧ risk=0 := by
  obtain ⟨da,ck,_,direct,cash,_⟩ := funds h m
  rw [due_iff h m,Award,mode,Triggered]
  constructor
  · rintro ⟨⟨_,_,_,_,_,⟨p,u⟩,i,j,b⟩,r⟩
    exact ⟨p,i.trans da,j.trans ck,u,b,by omega⟩
  · rintro ⟨p,i,j,u,b,rfl⟩
    obtain ⟨pick,reg,le⟩ := paid_path h m p
    exact ⟨⟨pick,reg,direct,cash,le,⟨p,u⟩,i.trans da.symm,j.trans ck.symm,b⟩,by omega⟩



theorem local_bridge {d : Dossier} {f : Facts} {x : ReturnToDebtor.View}
    (same : now d f x.event.source=x.event.received) (a k n l : Nat) :
    Award d f x a k n l ↔ ReturnToDebtor.claim (ReturnBeforeExpense.post d x)
        d.question.plan.trigger a k n l := by
  cases v : d.question.plan.trigger <;>
    simp only [Award,v,same,ReturnToDebtor.claim,ReturnBeforeExpense.post,
      ReturnToDebtor.arose,Triggered]

theorem now_ready (h : Law d f ns w) (r : Ready d)
    (instant : ∀ y ∈ d.book.rows, stamp f y=y.time) (j : EventId) :
    now d f j=received j d.book.rows := by
  apply (gross_iff h.1.1.1 f j _).mpr
  intro y m _
  have p : y.actual ∈ (actual d).input.story.raw.events :=
    List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨y,m,rfl⟩)
  rw [instant y m]
  exact ⟨r.2 y m,(h.1.1.2.1.2.2.1 _ p).1.1⟩

theorem earlier_rule (h : Law d f ns w) (m : x ∈ (table d w).items) (r : Ready d)
    (instant : ∀ y ∈ d.book.rows, stamp f y=y.time) (a k n l : Nat) :
    title d f x=some ⟨a,k,some ⟨n,l,n-now d f x.event.source⟩⟩ ↔
      ReturnToDebtor.claim (ReturnBeforeExpense.post d x) d.question.plan.trigger a k n l := by
  have eq := (funds h m).2.2.1
  rw [ready_identity r] at eq
  rw [due_iff h m,and_iff_left rfl,local_bridge ((now_ready h r instant _).trans eq.symm)]



theorem previous_iff {u : Immediate.Answer} {t : Inbox.Result}
    (s : Setup d f []) (r : Ready d) (empty : d.prior.payouts=[]) :
    ReimbursementCost.Gives d u t ↔
      ∃ w ∈ accepted d f [], w.duty=u ∧ table d w=t := by
  have z : basis (routing d f)=d := by
    rw [ready_identity r]; unfold basis; rw [←empty]
  rw [ReimbursementCost.graph,ReimbursementCost.SameCase]
  constructor
  · rintro ⟨_,rec,o,ys,b,k,record,full,adm,pkt,sch,disp⟩
    let w : Version := ⟨u,ys,b,k⟩
    have tab : table d w=t := disp
    refine ⟨w,(accepted_iff ..).mpr ⟨s,⟨?_,?_,?_⟩,?_,?_⟩,rfl,tab⟩
    · unfold ReturnBeforeExpense.JointFacts
      rw [z]
      exact ⟨o,record,full,adm,pkt,sch⟩
    · rw [z,tab]; exact rec
    · unfold Tracks
      rw [tab]
      intro y m
      obtain ⟨i,p,key⟩ := rec.2.2.2.2 y m
      refine ⟨i,p,key,iff_of_true ?_ (by simp [booked,r.2 y m])⟩
      rw [(rec.2.2.2.1 i p).2.2.2.2.1]
      exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨m,(beq_iff_eq ..).mpr key.symm⟩,rfl⟩
    · intro pre y post e
      rw [empty] at e
      cases pre <;> contradiction
    · exact fun y _ => Or.inl (by simp [back,empty,ReturnBeforeExpense.total,countBy])
  · rintro ⟨w,g,rfl,rfl⟩
    obtain ⟨_,⟨⟨o,a⟩,rec,_⟩,_⟩ := (accepted_iff ..).mp g
    rw [z] at a rec
    exact ⟨r,rec,o,w.letters,w.hearing,w.plan,a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2,rfl⟩


def permits (d : Dossier) (f : Facts) (w : Version) (ps : List Inbox.Only.Part) :=
  !ps.isEmpty && ps.all fun p => decide (0<p.amount) && p.what==.restitution &&
    (table d w).items.any fun i =>
      i.event.source==p.origin && i.debtor==p.fromDebtor && i.creditor==p.against &&
      (amount d f i).any fun n => decide (back d p.origin+Inbox.Only.total p.origin ps ≤ n)

def Permitted (d : Dossier) (f : Facts) (w : Version) (ps : List Inbox.Only.Part) :=
  ps≠[] ∧ ∀ p ∈ ps, 0<p.amount ∧ p.what=.restitution ∧
    ∃ x ∈ (table d w).items, x.event.source=p.origin ∧
      ∃ n l, Award d f x p.fromDebtor p.against n l ∧ Inbox.Only.total p.origin ps ≤ l

theorem permits_iff (d f w ps) : permits d f w ps=true ↔ Permitted d f w ps := by
  have ex (o : Option Nat) (m : Nat) :
      o.any (fun n => decide (m≤n))=true ↔ ∃ n, o=some n ∧ m≤n := by
    cases o <;> simp [Option.any]
  have ne : (!ps.isEmpty)=true ↔ ps≠[] := by cases ps <;> simp [List.isEmpty]
  simp only [permits,Permitted,Bool.and_eq_true,ne,List.all_eq_true,
    List.any_eq_true,beq_iff_eq,decide_eq_true_eq,ex,and_assoc,amount_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply exists_congr
  intro i
  apply and_congr_right; intro _
  apply and_congr_right; intro key
  rw [key]
  constructor
  · rintro ⟨a,b,n,t,le⟩
    exact ⟨n,n-back d p.origin,t,a.symm,b.symm,by omega,by omega⟩
  · rintro ⟨n,l,t,a,b,eq,le⟩
    exact ⟨a.symm,b.symm,n,t,by omega⟩

structure Account where
  source : EventId
  face : Nat
  gross : Nat
  credited : Nat
  expense : Nat
  confirmed : Nat
  returned : Nat
  right : Option Title
  deriving Repr, DecidableEq

def account (d : Dossier) (f : Facts) (x : ReturnToDebtor.View) : Account :=
  let j := x.event.source
  ⟨j,x.expense,received j d.book.rows,x.event.received,expense d.book j,now d f j,
    back d j,title d f x⟩

inductive Status where
  | invalidBook
  | unresolvedGift
  | invalidReference
  | noPlan
  | incompatibleReturn
  | admitted
  deriving Repr, DecidableEq

def status (d : Dossier) (f : Facts) (ns : List Note) :=
  if !(intact d) then Status.invalidBook
  else if d.book.rows.any (fun r => !(ReimbursementCost.own d.book r) &&
    f.gift r.wire.id == .unknown) then .unresolvedGift
  else if (plans d f).isEmpty then .noPlan
  else if !(setup d f ns) then .invalidReference
  else if (accepted d f ns).isEmpty then .incompatibleReturn
  else .admitted

structure Report where
  source : Dossier
  facts : Facts
  index : List Note
  events : List Life.Event
  legacy : ReturnBeforeExpense.Report
  outcome : Status


  rolePlans : List Version
  accounts : List (List Account)

def review (d : Dossier) (f : Facts) (ns : List Note := []) : Report :=
  let vs := accepted d f ns
  ⟨d,f,ns,journal d,ReturnBeforeExpense.review d ns,status d f ns,vs,
    vs.map fun w => (table d w).items.map (account d f)⟩

theorem retained (d f ns) :
    (review d f ns).source=d ∧ (review d f ns).facts=f ∧
    (review d f ns).events=journal d ∧
    (review d f ns).legacy.strictResult=Integrated.evaluate (actual d) strict ∧
    (review d f ns).legacy.previous=ReimbursementCost.evaluateAt d ∧
    (review d f ns).legacy.roleResult=Integrated.evaluate (comparison d) strict := by
  repeat' first | apply And.intro | rfl

theorem public_iff (d f ns xs) :
    xs ∈ (review d f ns).accounts ↔
    ∃ w, Law d f ns w ∧ (table d w).items.map (account d f)=xs := by
  simp only [review,List.mem_map,accepted_iff]

theorem request_iff (d f ns ps) :
    (review d f ns).rolePlans.any (fun w => permits d f w ps)=true ↔
    ∃ w, Law d f ns w ∧ Permitted d f w ps := by
  simp only [review,List.any_eq_true,accepted_iff,permits_iff]




theorem at_source {e : Dossier} {g : Facts} {j : EventId}
    (rows : d.book.rows=e.book.rows) (cut : d.packet.asOf=e.packet.asOf)
    (same : ∀ r ∈ d.book.rows, r.wire.source=j →
      ReimbursementCost.own d.book r=ReimbursementCost.own e.book r ∧ stamp f r=stamp g r) :
    now d f j=now e g j := by
  unfold now charge
  rw [cut,←rows]
  revert same
  induction d.book.rows with
  | nil => intro; rfl
  | cons r rs ih =>
    intro eq
    rw [countBy,countBy,ih (fun y m => eq y (.tail _ m))]
    by_cases h : r.wire.source=j
    · obtain ⟨a,b⟩ := eq r (.head _) h
      simp only [ReimbursementCost.debitOf,a,b]
    · simp [h]




theorem indifference {e : Dossier} {g : Facts} {vs : List Note}
    {v : Version} {y : ReturnToDebtor.View}
    (h : Law d f ns w) (i : Law e g vs v)
    (mx : x ∈ (table d w).items) (my : y ∈ (table e v).items)
    (mode : d.question.plan.trigger=.receipt1238) (mode' : e.question.plan.trigger=.receipt1238)
    (src : x.event.source=y.event.source) (terms : d.terms=e.terms)
    (history : d.events=e.events) (rows : d.book.rows=e.book.rows)
    (returns : d.prior.payouts=e.prior.payouts) (cut : d.packet.asOf=e.packet.asOf)
    (same : ∀ r ∈ d.book.rows, r.wire.source=x.event.source →
      ReimbursementCost.own d.book r=ReimbursementCost.own e.book r ∧ stamp f r=stamp g r) :
    title d f x=title e g y := by
  obtain ⟨_,⟨a,ma,ka,_,_,fa⟩,_⟩ := h.2.1.2.1.2.2.2.1 _ mx
  obtain ⟨_,⟨b,mb,kb,_,_,fb⟩,_⟩ := i.2.1.2.1.2.2.2.1 _ my
  change a ∈ d.events at ma
  change b ∈ e.events at mb
  rw [←history] at mb
  have uniq := h.1.1.1.2.2.2.2.2.2.1
  have ab : a=b := ReimbursementCost.unique_of_key uniq
    (List.mem_append_of_mem_left _ ma) (List.mem_append_of_mem_left _ mb)
    (ka.trans (src.trans kb.symm))
  change ReimbursementCost.face d.terms a=x.expense at fa
  change ReimbursementCost.face e.terms b=y.expense at fb
  rw [terms,ab,fb] at fa
  have paid := at_source rows cut same
  have eq (t : Title) : title d f x=some t ↔ title e g y=some t := by
    rcases t with ⟨a,k,_|⟨n,l,u⟩⟩
    · rw [open_iff h mx,open_iff i my,mode,mode',paid,src,terms,fa]
    · rw [receipt_iff h mx mode,receipt_iff i my mode',paid,src,terms,fa]
      simp only [back,returns]
  cases u : title d f x with
  | some t => exact ((eq t).mp u).symm
  | none =>
    cases z : title e g y with
    | none => rfl
    | some t => have r := (eq t).mpr z; rw [u] at r; contradiction

theorem admitted_iff (d f ns) :
    (review d f ns).outcome=.admitted ↔ ∃ w, Law d f ns w := by
  have ne (xs : List Version) : xs.isEmpty=false ↔ ∃ w, w ∈ xs := by
    cases xs with
    | nil => simp [List.isEmpty]
    | cons x xs => exact ⟨fun _ => ⟨x,.head _⟩,fun _ => rfl⟩
  change status d f ns=.admitted ↔ _
  constructor
  · intro p
    have q : (accepted d f ns).isEmpty=false := by
      cases e : (accepted d f ns).isEmpty with
      | false => rfl
      | true => unfold status at p; rw [e] at p; split at p <;> repeat' first | contradiction | split at p
    simpa only [accepted_iff] using (ne _).mp q
  · rintro ⟨w,h⟩
    have clean : (d.book.rows.any (fun r => !(ReimbursementCost.own d.book r) &&
        f.gift r.wire.id == .unknown))=false := by
      apply Bool.eq_false_iff.mpr
      simp only [Ne, List.any_eq_true]
      rintro ⟨r,m,b⟩
      simp only [Bool.and_eq_true,Bool.not_eq_true,beq_iff_eq] at b
      exact ((h.1.2.1 r m).2 (by simpa using b.1)).1 b.2
    have p := (ne _).mpr ⟨w,(plans_iff ..).mpr h.2.1⟩
    have q := (ne _).mpr ⟨w,(accepted_iff ..).mpr h⟩
    simp [status,(intact_iff _).mpr h.1.1,clean,(setup_iff ..).mpr h.1,p,q]




theorem full_iff (h : Law d f ns w) (m : x ∈ (table d w).items)
    (mode : d.question.plan.trigger=.receipt1238)
    (full : received x.event.source d.book.rows=x.expense) :
    title d f x=some ⟨d.terms.original,d.terms.creditor,
      some ⟨x.expense,x.expense-back d x.event.source,0⟩⟩ ↔
    ∀ r ∈ d.book.rows, r.wire.source=x.event.source →
      ReimbursementCost.own d.book r=true ∧ (stamp f r).through d.packet.asOf=true := by
  rw [receipt_iff h m mode,←gross_iff h.1.1.1 f x.event.source
      (fun u => u.through d.packet.asOf),full]
  change _ ↔ now d f x.event.source=x.expense
  constructor
  · exact fun k => k.2.1
  · intro eq
    obtain ⟨_,⟨_,_,_,_,p,k⟩,_⟩ := h.2.1.2.1.2.2.2.1 _ m
    have le : back d x.event.source ≤ x.expense := by
      rcases h.2.2.2 _ m with z|⟨n,l,g⟩
      · rw [z]; exact Nat.zero_le _
      · obtain ⟨_,_,_,_,_,t,_,_,b⟩ := g
        rw [mode,Triggered] at t
        rw [←t.2.2,←b]; exact Nat.le_add_right _ _
    rw [k] at p
    exact ⟨eq.symm ▸ p,eq,rfl,rfl,rfl,Nat.add_sub_of_le le,rfl⟩

end Dogma.Repeat.GiftLedger
