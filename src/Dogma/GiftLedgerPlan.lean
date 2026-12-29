import Dogma.GiftLedger




set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
namespace Dogma.Repeat.GiftLedger
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison documented Documented own received
  expense reconcile Reconciled debitOf)
open ReturnBeforeExpense (Note Cash Version journal basis table versions JointFacts
  apartFromTime paperFree inJournal locate right atRow total back pinned Linked CanPay transact)



def ceiling (v : FilingReview.Reading) (paper : Bool) (cost face : Nat) : Option Nat :=
  match v with
  | .filing1239 => if paper then some face else none
  | .receipt1238 | .fullReceipt => if 0<cost ∧ cost=face then some face else none
  | .firstReceipt => if 0<cost then some face else none
  | .proportional => if 0<cost then some cost else none

def Triggered (v : FilingReview.Reading) (paper : Bool) (cost face n : Nat) : Prop :=
  match v with
  | .filing1239 => paper=true ∧ n=face
  | .receipt1238 | .fullReceipt => 0<cost ∧ cost=face ∧ n=face
  | .firstReceipt => 0<cost ∧ n=face
  | .proportional => 0<cost ∧ n=cost

theorem ceiling_iff (v paper cost face n) :
    ceiling v paper cost face=some n ↔ Triggered v paper cost face n := by
  cases v <;> simp only [ceiling,Triggered] <;> split <;> simp_all [eq_comm,and_assoc]
  all_goals omega

def Award (d : Dossier) (f : Facts) (x : ReturnToDebtor.View) (a k n left : Nat) :=
  x.event.elected=some .repeatRegress ∧ x.event.permitted.regress=true ∧
  x.direct=0 ∧ x.event.received=x.event.paid ∧ x.event.paid≤x.expense ∧
  Triggered d.question.plan.trigger x.event.document (now d f x.event.source) x.expense n ∧
  a=x.debtor ∧ k=x.creditor ∧ back d x.event.source+left=n

def amount (d : Dossier) (f : Facts) (x : ReturnToDebtor.View) :=
  if x.event.elected=some .repeatRegress ∧ x.event.permitted.regress=true ∧
    x.direct=0 ∧ x.event.received=x.event.paid ∧ x.event.paid≤x.expense then
    ceiling d.question.plan.trigger x.event.document (now d f x.event.source) x.expense
  else none

theorem amount_iff (d f x a k n l) :
    Award d f x a k n l ↔ amount d f x=some n ∧ a=x.debtor ∧ k=x.creditor ∧
      back d x.event.source+l=n := by
  unfold amount Award
  split
  · next h => simp only [ceiling_iff,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,true_and]
  · next h =>
    rw [false_and, iff_false]
    exact fun z => h ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1⟩



def limit (d : Dossier) (f : Facts) (x : ReturnToDebtor.View) :=
  decide (back d x.event.source ≤ (amount d f x).getD 0)

theorem limit_iff (d f x) : limit d f x=true ↔
    back d x.event.source=0 ∨ ∃ n l, Award d f x x.debtor x.creditor n l := by
  simp only [limit,decide_eq_true_eq,amount_iff]
  cases amount d f x with
  | none => simp
  | some m =>
    simp only [Option.getD,Option.some.injEq,true_and]
    constructor
    · intro le
      exact Or.inr ⟨m,m-back d x.event.source,rfl,Nat.add_sub_of_le le⟩
    · rintro (e|⟨n,l,u,v⟩) <;> omega



def identified (d : Dossier) (f : Facts) (r : ReimbursementCost.Payment) :=
  if own d.book r then r.time.through (stamp f r)
  else f.gift r.wire.id != .unknown &&
    (d.prior.payouts.all fun c => c.settledBy != r.wire.id || f.gift r.wire.id == .onAccount)

def Identified (d : Dossier) (f : Facts) (r : ReimbursementCost.Payment) :=
  (own d.book r=true → r.time.through (stamp f r)=true) ∧
  (own d.book r=false → f.gift r.wire.id≠.unknown ∧
    ∀ c ∈ d.prior.payouts, c.settledBy=r.wire.id → f.gift r.wire.id=.onAccount)

theorem identified_iff (d f r) : identified d f r=true ↔ Identified d f r := by
  cases e : own d.book r <;>
    simp [Identified,identified,e,List.all_eq_true]
  intro _
  exact forall_congr' fun c => forall_congr' fun _ => by
    by_cases h : c.settledBy=r.wire.id <;> simp [h]

def reference (d : Dossier) (f : Facts) (s : Note) :=
  match s.link with
  | .document _ => true
  | .receipt id => d.book.rows.any fun r =>
    r.wire.id==id && r.wire.source==s.row.source && own d.book r &&
      (stamp f r).earlier (atEvent s.row.event)

def Reference (d : Dossier) (f : Facts) (s : Note) : Prop :=
  match s.link with
  | .document _ => True
  | .receipt id => ∃ r ∈ d.book.rows, r.wire.id=id ∧ r.wire.source=s.row.source ∧
    own d.book r=true ∧ (stamp f r).earlier (atEvent s.row.event)=true

theorem reference_iff (d f s) : reference d f s=true ↔ Reference d f s := by
  unfold reference Reference
  cases s.link <;> simp [List.any_eq_true,and_assoc]




def intact (d : Dossier) :=
  documented d && simultaneous (actual d) d.packet &&
  ReimbursementCost.distinct Life.Event.id (journal d) &&
  (d.book.rows.all fun r =>
    (d.prior.documents.all fun x => x.key != r.wire.id && stampOf x != r.time) &&
    decide (r.wire.id ∉ Pathway.mentioned d.events) &&
    decide (r.wire.id ∉ Pathway.linked d.prior.base.story.rules.link)) &&
  (d.book.other.all fun x => x.time.through d.packet.asOf &&
    (journal d).all fun e => e.id != x.id) &&
  (d.book.papers.all fun x => x.issued.through d.packet.asOf) &&
  (d.book.lots.all fun x => x.available.through d.packet.asOf) &&
  (d.prior.payouts.all (paperFree d)) && (d.prior.payouts.all (inJournal d)) &&
  (DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts).isNone

def Intact (d : Dossier) :=
  Documented d ∧ OneCut (actual d) d.packet ∧ ReimbursementCost.Unique Life.Event.id (journal d) ∧
  (∀ r ∈ d.book.rows,
    (∀ x ∈ d.prior.documents, x.key≠r.wire.id ∧ stampOf x≠r.time) ∧
    r.wire.id ∉ Pathway.mentioned d.events ∧
    r.wire.id ∉ Pathway.linked d.prior.base.story.rules.link) ∧
  (∀ x ∈ d.book.other, x.time.through d.packet.asOf=true ∧
    ∀ e ∈ journal d, e.id≠x.id) ∧
  (∀ x ∈ d.book.papers, x.issued.through d.packet.asOf=true) ∧
  (∀ x ∈ d.book.lots, x.available.through d.packet.asOf=true) ∧
  (∀ r ∈ d.prior.payouts, ∀ x ∈ d.prior.documents, x.key≠r.id ∧ stampOf x≠atEvent r.event) ∧
  (∀ r ∈ d.prior.payouts, inJournal d r=true) ∧
  DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts=none

theorem intact_iff (d) : intact d=true ↔ Intact d := by
  have nn {α : Type} (v : Option α) : v.isNone=true ↔ v=none := by cases v <;> simp
  simp only [intact,Intact,ReimbursementCost.documented_iff,simultaneous_iff,
    ReimbursementCost.distinct_iff,Bool.and_eq_true,List.all_eq_true,paperFree,
    decide_eq_true_eq,bne_iff_ne,and_assoc,nn]

def setup (d : Dossier) (f : Facts) (ns : List Note) :=
  intact d && d.book.rows.all (identified d f) && decide (d.prior.base.offers=[]) &&
  (ns.all fun s => decide (s.row ∈ d.prior.payouts) && reference d f s) &&
  apartFromTime (routing d f)

def Setup (d : Dossier) (f : Facts) (ns : List Note) :=
  Intact d ∧ (∀ r ∈ d.book.rows, Identified d f r) ∧ d.prior.base.offers=[] ∧
  (∀ s ∈ ns, s.row ∈ d.prior.payouts ∧ Reference d f s) ∧
  apartFromTime (routing d f)=true

theorem setup_iff (d f ns) : setup d f ns=true ↔ Setup d f ns := by
  simp only [setup,Setup,intact_iff,identified_iff,reference_iff,
    Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc]




def fits (d : Dossier) (f : Facts) (pre : List Cash) (r : Cash) (a : Series.Entry) :=
  let h := atRow a.history pre r
  let cap := ceiling d.question.plan.trigger h.filedFully (beforeCharge d f r) h.e.claim.limit
  cap.any fun n => decide (total r.source pre+r.amount≤n)

def Fits (d : Dossier) (f : Facts) (pre : List Cash) (r : Cash) (a : Series.Entry) :=
  let h := atRow a.history pre r
  ∃ n, Triggered d.question.plan.trigger h.filedFully (beforeCharge d f r) h.e.claim.limit n ∧
    total r.source pre+r.amount≤n

theorem fits_iff (d f pre r a) : fits d f pre r a=true ↔ Fits d f pre r a := by
  unfold fits Fits
  dsimp only
  simp only [←ceiling_iff]
  cases ceiling _ _ _ _ <;> simp [Option.any]

def pay (d : Dossier) (f : Facts) (ns : List Note) (w : Version) (pre : List Cash) (r : Cash) :=
  let b := routing d f
  pinned b ns pre r && match locate w r with
    | [a] => (transact b pre r a.history (right b w a)).toOption.isSome && fits d f pre r a
    | _ => false

def PaymentLaw (d : Dossier) (f : Facts) (ns : List Note) (w : Version)
    (pre : List Cash) (r : Cash) :=
  let b := routing d f
  Linked b ns pre r ∧ ∃ a, locate w r=[a] ∧ CanPay b pre r a.history (right b w a) ∧
    Fits d f pre r a

theorem pay_iff (d f ns w pre r) : pay d f ns w pre r=true ↔ PaymentLaw d f ns w pre r := by
  have ok {α β : Type} (x : Except α β) : x.toOption.isSome=true ↔ ∃ y, x=.ok y := by
    cases x <;> simp [Except.toOption]
  cases e : locate w r with
  | nil => simp [pay,PaymentLaw,e]
  | cons a xs =>
    cases xs <;> simp [pay,PaymentLaw,e,ReturnBeforeExpense.pinned_iff,ok,
      ReturnBeforeExpense.transact_iff,fits_iff]

def allRows (d : Dossier) (f : Facts) (ns : List Note) (w : Version) (pre : List Cash) :
    List Cash → Bool
  | [] => true
  | r::rs => pay d f ns w pre r && allRows d f ns w (pre++[r]) rs

theorem allRows_iff (d f ns w past rs) :
    allRows d f ns w past rs=true ↔
    ∀ pre r post, rs=pre++r::post → PaymentLaw d f ns w (past++pre) r := by
  induction rs generalizing past with
  | nil =>
    refine ⟨fun _ pre r post e => ?_,fun _ => rfl⟩
    cases pre <;> contradiction
  | cons x xs ih =>
    rw [allRows,Bool.and_eq_true,pay_iff,ih]
    constructor
    · rintro ⟨p,q⟩ (_|⟨a,as⟩) r post e
      · cases e; simpa using p
      · obtain ⟨rfl,tailEq⟩ := List.cons.inj e
        simpa [List.append_assoc] using q as r post tailEq
    · intro v
      refine ⟨by simpa using v [] x xs rfl,fun pre r post e => ?_⟩
      simpa [List.append_assoc] using v (x::pre) r post (by simp [e])



def tracks (d : Dossier) (f : Facts) (w : Version) :=
  d.book.rows.all fun r => (table d w).items.any fun x =>
    x.event.source==r.wire.source &&
    (decide (r.wire.mark ∈ x.event.used) == booked f d.book r)

def Tracks (d : Dossier) (f : Facts) (w : Version) :=
  ∀ r ∈ d.book.rows, ∃ x ∈ (table d w).items, x.event.source=r.wire.source ∧
    (r.wire.mark ∈ x.event.used ↔ booked f d.book r=true)

theorem tracks_iff (d f w) : tracks d f w=true ↔ Tracks d f w := by
  have eq (p : Prop) [Decidable p] (b : Bool) : decide p=b ↔ (p ↔ b=true) := by
    cases b <;> simp
  simp only [tracks,Tracks,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq,eq]

def plans (d : Dossier) (f : Facts) :=
  (versions (routing d f)).filter fun w =>
    reconcile (basis (routing d f)) w.duty (table d w) && tracks d f w

def Shared (d : Dossier) (f : Facts) (w : Version) :=
  JointFacts (routing d f) w ∧ Reconciled (basis (routing d f)) w.duty (table d w) ∧
  Tracks d f w

theorem plans_iff (d f w) : w ∈ plans d f ↔ Shared d f w := by
  simp only [plans,Shared,List.mem_filter,ReturnBeforeExpense.versions_iff,
    ReimbursementCost.reconcile_iff,Bool.and_eq_true,tracks_iff]

def accepted (d : Dossier) (f : Facts) (ns : List Note) :=
  if setup d f ns then (plans d f).filter fun w =>
    allRows d f ns w [] d.prior.payouts && (table d w).items.all (limit d f)
  else []

def Law (d : Dossier) (f : Facts) (ns : List Note) (w : Version) :=
  Setup d f ns ∧ Shared d f w ∧
  (∀ pre r post, d.prior.payouts=pre++r::post → PaymentLaw d f ns w pre r) ∧
  ∀ x ∈ (table d w).items,
    back d x.event.source=0 ∨ ∃ n l, Award d f x x.debtor x.creditor n l

theorem accepted_iff (d f ns w) : w ∈ accepted d f ns ↔ Law d f ns w := by
  unfold accepted Law
  rw [←setup_iff]
  split
  · next h =>
    simp only [h,true_and,List.mem_filter,plans_iff,Bool.and_eq_true,allRows_iff,
      List.nil_append,List.all_eq_true,limit_iff]
  · next h => simp [h]

theorem one_plan {d : Dossier} {f : Facts} {ns : List Note} {w : Version}
    (h : Law d f ns w) :
    let i := comparison (basis (routing d f))
    ∃ z π, Inbox.Accepted i d.packet d.question z w.duty w.letters w.hearing w.plan ∧
      Integrated.evaluate i strict=.ok z ∧ PlanCheck.Compatible z.answer π ∧
      PlanCheck.Across i.input z.answer π ∧ w.plan.course≠[] ∧
      w.plan.course.map Series.origin=Series.sources z w.duty.duty ∧
      (∀ a ∈ w.plan.course, Extends a.history.e.file a.row.facts ∧
        MayClaim d.question.plan.notice a.row.facts a.row.rights ∧
        Grant d.packet d.question w.hearing.letter a.row.rights (right d w a)) ∧
      (∀ a ∈ w.plan.course, ∀ b ∈ w.plan.course, Series.origin a≠Series.origin b →
        ∀ m ∈ a.history.actual.payments, ∀ n ∈ b.history.actual.payments,
        m.payment≠n.payment ∧ (d.question.unit=.together → m.path=n.path)) := by
  let i := comparison (basis (routing d f))
  obtain ⟨z,record⟩ := h.2.1.1
  have ok : Inbox.Accepted i d.packet d.question z w.duty w.letters w.hearing w.plan :=
    (Inbox.schedule ..).mpr record
  obtain ⟨π,_,run,k,j,_,_,_,ne,s,t,_⟩ := Inbox.sameBook ok
  refine ⟨z,π,ok,run,k,j,ne,s.trans t,fun a m => ?_,
    fun _ ma _ mb e _ x _ y => Inbox.onceOnly ok ma mb e x y⟩
  obtain ⟨v,b,c,_⟩ := Inbox.determined ok m
  exact ⟨v,b,c⟩

theorem confirmed_before {d : Dossier} {f : Facts} {ns : List Note} {w : Version}
    (h : Law d f ns w) {pre post : List Cash} {r : Cash}
    (cut : d.prior.payouts=pre++r::post) :
    ∃ a ∈ w.plan.course, Series.origin a=r.source ∧
      (atRow a.history pre r).pick d.question.plan.election=some .repeatRegress ∧
      (right d w a).regress=true ∧ a.row.facts.noRetention=true ∧
      r.payee=a.history.e.claim.debtor ∧ r.payer=a.history.file.creditor ∧
      0<r.amount ∧ Fits d f pre r a ∧
      (d.question.plan.trigger=.proportional →
        total r.source pre+r.amount ≤ beforeCharge d f r) ∧
      (beforeCharge d f r=0 → d.question.plan.trigger=.filing1239 ∧
        (atRow a.history pre r).filedFully=true) := by
  obtain ⟨_,a,loc,⟨id,_,_,sup,_⟩,ok⟩ := h.2.2.1 _ _ _ cut
  have m : a ∈ locate w r := by rw [loc]; simp
  obtain ⟨mem,key⟩ := List.mem_filter.mp m
  obtain ⟨z,π,ad,_⟩ := one_plan h
  have pp : (r.payer,r.payee)=(a.history.file.creditor,a.history.e.claim.debtor) :=
    id.2.2.2.2.2.1
  obtain ⟨law,_,reg⟩ := Inbox.rightsAtCost ad mem
  have yes := sup.2.2.1
  have fact := (law.2.mp (reg.mp yes).1).1
  refine ⟨a,mem,(beq_iff_eq ..).mp key,sup.1,yes,fact,(Prod.mk.inj pp).2,
    (Prod.mk.inj pp).1,id.2.2.2.2.2.2,ok,?_,?_⟩
  · intro v
    obtain ⟨n,t,le⟩ := ok
    rw [v,Triggered] at t
    exact t.2 ▸ le
  · intro zero
    obtain ⟨n,t,_⟩ := ok
    cases v : d.question.plan.trigger <;> rw [v,Triggered,zero] at t <;> simp_all only
      [Nat.lt_irrefl,false_and,not_false_eq_true, true_and]



theorem before_iff {d : Dossier} {f : Facts} {ns : List Note} (h : Setup d f ns) (r : Cash) :
    beforeCharge d f r ≤ ReturnBeforeExpense.priorExpense d r ∧
    (beforeCharge d f r=ReturnBeforeExpense.priorExpense d r ↔
      ∀ x ∈ d.book.rows, x.wire.source=r.source → own d.book x=true →
        before x.actual r.event=true → (stamp f x).earlier (atEvent r.event)=true) := by
  have per : ∀ x ∈ d.book.rows, own d.book x=true →
      0<debitOf d.book x ∧ ((stamp f x).earlier (atEvent r.event)=true →
        before x.actual r.event=true) := by
    intro x m ox
    constructor
    · rw [(ReimbursementCost.lineCost h.1.1.2 m).2.1.mpr ox]
      exact (ReimbursementCost.perRow h.1.1.2 m).1.2.2.2.2.2.2
    · intro e
      exact Inbox.earlier_of_through ((h.2.1 x m).1 ox) e
  unfold beforeCharge charge ReturnBeforeExpense.priorExpense
  revert per
  induction d.book.rows with
  | nil => simp [ReimbursementCost.countBy]
  | cons a xs ih =>
    intro per
    obtain ⟨le,eq⟩ := ih (fun x m => per x (.tail _ m))
    have p := per a (.head _)
    simp only [List.mem_cons,or_imp,forall_and,forall_eq,←eq,List.filter_cons]
    by_cases j : a.wire.source=r.source <;>
      cases e : before a.actual r.event <;>
      cases g : own d.book a <;>
      cases k : (stamp f a).earlier (atEvent r.event) <;>
      simp [ReimbursementCost.countBy,debitOf,j,e,g,k] at p le ⊢ <;> try omega
    have lt := Nat.lt_of_le_of_lt le (Nat.lt_add_of_pos_left p)
    exact ⟨Nat.le_of_lt lt,Nat.ne_of_lt lt⟩

end Dogma.Repeat.GiftLedger
