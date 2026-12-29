import Dogma.ReturnBeforeExpenseLedger


set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
namespace Dogma.Repeat.ReturnBeforeExpense
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense title Gives)
open ReturnToDebtor (claim arose)
open Inbox.Only (Part Rule together)

variable {d : Dossier} {ns : List Note} {w : Version} {x : Item}

theorem acceptedBasis (h : Law d ns w) :
    ∃ z, Inbox.Accepted (comparison (basis d)) d.packet d.question z w.duty
      w.letters w.hearing w.plan := by
  simp only [Inbox.schedule]
  exact h.2.1

theorem prior (h : Law d ns w) : Gives (basis d) w.duty (table d w) := by
  obtain ⟨z,m⟩ := acceptedBasis h
  exact (ReimbursementCost.gives_iff ..).mpr
    ⟨h.1.1,h.2.2.1,(Inbox.graph ..).mpr ⟨z,_,_,_,m,rfl⟩⟩



theorem onePlan (h : Law d ns w) :
    ∃ z π, Inbox.Accepted (comparison (basis d)) d.packet d.question z w.duty
      w.letters w.hearing w.plan ∧ PlanCheck.Compatible z.answer π ∧
      PlanCheck.Across (comparison (basis d)).input z.answer π ∧
      w.plan.course≠[] ∧
      (settled d w).items.map (fun a => a.event.source)=Series.sources z w.duty.duty ∧
      ∀ a ∈ w.plan.course, ∀ b ∈ w.plan.course, Series.origin a≠Series.origin b →
        ∀ m ∈ a.history.actual.payments, ∀ n ∈ b.history.actual.payments,
          m.payment≠n.payment ∧ (d.question.unit=.together → m.path=n.path) := by
  obtain ⟨z,g⟩ := acceptedBasis h
  obtain ⟨π,_,_,k,l,_,_,_,ne,v,y,_⟩ := Inbox.sameBook g
  refine ⟨z,π,g,k,l,ne,?_,fun _ i _ j f _ a _ b => Inbox.onceOnly g i j f a b⟩
  simp only [settled,table,Inbox.display,List.map_map]
  exact v.trans y

theorem basisMoney (h : Law d ns w) (m : x ∈ (table d w).items) :
    x.event.regained=0 ∧ x.event.received=expense d.book x.event.source ∧
    x.debtor=d.terms.original ∧ x.creditor=d.terms.creditor := by
  obtain ⟨⟨_,_,a,c,_,_,_,_,b⟩,_,e⟩ := ReimbursementCost.money (prior h) m
  exact ⟨b,e,a,c⟩

theorem amounts (h : Law d ns w) (m : x ∈ (settled d w).items) :
    x.event.regained=back d x.event.source ∧
    x.event.received=expense d.book x.event.source ∧
    x.debtor=d.terms.original ∧ x.creditor=d.terms.creditor ∧
    x.event.paid=x.event.received ∧ x.direct=0 ∧
    ∀ a, a ∈ x.event.used ↔
      ∃ r ∈ d.book.rows, r.wire.source=x.event.source ∧ r.wire.mark=a := by
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,e,a,c⟩ := basisMoney h j
  obtain ⟨_,_,_,_,_,zero,p,u,_⟩ := (ReimbursementCost.money (prior h) j).1
  exact ⟨rfl,e,a,c,u.trans p.symm,zero,fun _ => ReimbursementCost.reverseMark (prior h) j _⟩

theorem priorClaim (h : Law d ns w) (m : x ∈ (table d w).items) (a c n r) :
    x.event.decision=.due a c n r ↔ claim x d.question.plan.trigger a c n r := by
  obtain ⟨_,_,_,e,f⟩ := (ReimbursementCost.gives_iff ..).mp (prior h)
  exact Inbox.debtor_iff e f m a c n r

theorem adjust (d : Dossier) (x : Item) (zero : x.event.regained=0) (v a c n r) :
    claim (post d x) v a c n r ↔ claim x v a c n (back d x.event.source+r) := by
  have same : arose (post d x) n v ↔ arose x n v := by cases v <;> exact Iff.rfl
  unfold claim
  rw [same,zero,Nat.zero_add]
  exact Iff.rfl



theorem debtor_iff (h : Law d ns w) (m : x ∈ (settled d w).items) (a c n r) :
    x.event.decision=.due a c n r ↔ claim x d.question.plan.trigger a c n r := by
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
  rw [adjust d y (basisMoney h j).1,←priorClaim h j]
  have lim := h.2.2.2.2 y j
  cases v : y.event.decision <;> simp [post,v] <;>
    try exact Iff.rfl
  rename_i a' c' n' u
  have le : back d y.event.source≤u := by
    rcases lim with z|⟨_,_,_,_,t,k⟩
    · rw [z]; exact Nat.zero_le _
    · rw [v] at t; cases t; exact k
  have z : u-back d y.event.source=r ↔ u=back d y.event.source+r := by omega
  simp only [z,iff_self,implies_true]

theorem title_iff (h : Law d ns w) (m : x ∈ (settled d w).items) (a c n r over) :
    title d x=some ⟨a,c,some ⟨n,r,over⟩⟩ ↔
    claim x d.question.plan.trigger a c n r ∧ over=n-expense d.book x.event.source := by
  rw [←debtor_iff h m]
  cases e : x.event.decision <;> simp [title,e,eq_comm,and_assoc,and_comm,and_left_comm]
  intro _ _ e _; rw [e]

theorem limits (h : Law d ns w) (m : x ∈ (settled d w).items)
    {a c n r} (yes : x.event.decision=.due a c n r) :
    a=d.terms.original ∧ c=d.terms.creditor ∧ back d x.event.source+r=n ∧
    x.direct+n≤x.expense ∧ expense d.book x.event.source+(account d x).suretyLeft=x.expense ∧
    (d.question.plan.trigger=.receipt1238 ∨ d.question.plan.trigger=.proportional ∨
     d.question.plan.trigger=.fullReceipt → n≤expense d.book x.event.source) := by
  have g := (debtor_iff h m ..).mp yes
  obtain ⟨bal,le,dir,deb,cr⟩ := Inbox.Only.cap _ _ _ _ _ _ g
  obtain ⟨b,e,y,z,p,_,_⟩ := amounts h m
  rw [b] at bal
  have bound := g.2.2.2.2.1
  have time := g.2.2.2.2.2.1
  refine ⟨deb.trans y,cr.trans z,bal,by rw [dir,Nat.zero_add];exact le,?_,?_⟩
  · rw [←e,←p];exact Nat.add_sub_of_le bound
  · rw [←e]
    rintro (v|v|v) <;> rw [v,arose] at time <;> omega



theorem partial_iff (h : Law d ns w) (m : x ∈ (settled d w).items)
    (v : d.question.plan.trigger=.receipt1238) (p n : Nat) :
    x.event.decision=.partialReceipt p n ↔
    0<p ∧ p=expense d.book x.event.source ∧ p<n ∧ n=x.expense ∧ back d x.event.source=0 := by
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
  have q := ReimbursementCost.partial_iff (prior h) j v p n
  have f : (post d y).event.decision=.partialReceipt p n ↔ y.event.decision=.partialReceipt p n :=
    by cases a : y.event.decision <;> simp [post,a]
  rw [f]
  constructor
  · intro t
    obtain ⟨a,b,c,e,_⟩ := q.mp t
    refine ⟨a,b,c,e,?_⟩
    rcases h.2.2.2.2 y j with k|⟨_,_,_,_,g,_⟩
    · exact k
    · rw [t] at g;contradiction
  · rintro ⟨a,b,c,e,_⟩
    exact q.mpr ⟨a,b,c,e,rfl⟩



def Same (x y : Item) :=
  x.event.source=y.event.source ∧ x.event.elected=y.event.elected ∧
  x.event.permitted=y.event.permitted ∧ x.direct=y.direct ∧
  x.event.received=y.event.received ∧ x.event.paid=y.event.paid ∧
  x.event.document=y.event.document ∧ x.expense=y.expense ∧
  x.debtor=y.debtor ∧ x.creditor=y.creditor ∧ x.event.regained=y.event.regained

theorem conservative (h : Law d ns w) (m : x ∈ (settled d w).items)
    {u t y} (g : Gives d u t) (j : y ∈ t.items) (same : Same x y) (a c n r) :
    x.event.decision=.due a c n r ↔ y.event.decision=.due a c n r := by
  obtain ⟨_,_,_,e,f⟩ := (ReimbursementCost.gives_iff ..).mp g
  rw [debtor_iff h m,Inbox.debtor_iff e f j]
  obtain ⟨_,p,l,z,b,k,t1,t2,i,o,s⟩ := same
  cases d.question.plan.trigger <;> simp only [claim,arose,p,l,z,b,k,t1,t2,i,o,s]

theorem unchanged (h : Law d ns w) (empty : d.prior.payouts=[]) :
    Gives d w.duty (settled d w) ∧ settled d w=table d w := by
  have eq : basis d=d := by
    unfold basis; rw [←empty]
  have same : (table d w).items.map (post d)=(table d w).items := by
    have go (ys : List Item) (p : ∀ y ∈ ys, y.event.regained=0) :
        ys.map (post d)=ys := by
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        have z := p _ (.head _)
        rw [List.map,ih (fun x m => p _ (.tail _ m))]
        congr 1
        obtain ⟨⟨a,b,c,g,j,k,o,r,u,t⟩,args⟩ := y
        change k=0 at z
        subst k
        cases t <;> simp [post,back,empty,total,ReimbursementCost.countBy]
    exact go _ (fun y j => (basisMoney h j).1)
  have z : settled d w=table d w := by unfold settled;dsimp only;rw [same]
  simp only [z,iff_self,implies_true]
  exact ⟨eq ▸ prior h,trivial⟩




theorem rowEvidence (h : Law d ns w) {pre post : List Cash} {r : Cash}
    (atPos : d.prior.payouts=pre++r::post) :
    ((review d ns).events.filter (fun e => e.id==r.id)=[r.event]) ∧
    d.prior.payouts.filter (fun p => p.id==r.id)=[r] ∧
    Linked d ns pre r ∧ 0<r.amount ∧
    ∃ a ∈ w.plan.course, Series.origin a=r.source ∧
      r.payee=a.history.e.claim.debtor ∧ r.payer=a.history.file.creditor ∧
      r.debt=a.history.e.second.debt ∧ before a.history.e.second r.event=true ∧
      (atEvent r.event).through d.packet.asOf=true ∧
      let b := atRow a.history pre r
      let p := right d w a
      b.file.received=priorExpense d r ∧
      p.regress=true ∧ a.row.facts.noRetention=true ∧
      ∃ n left, assess b d.question.plan p=.due r.payee r.payer n left ∧
        total r.source pre+left=n ∧ r.amount≤left ∧
        assess (Pathway.update b (step r)) d.question.plan p=
          .due r.payee r.payer n (left-r.amount) := by
  have mem : r ∈ d.prior.payouts := by rw [atPos];exact List.mem_append_of_mem_right _ (.head _)
  obtain ⟨once,key⟩ := h.1.2.2.2.2.2.1 r mem
  obtain ⟨ln,_,a,whereAt,⟨ident,n,l,g,ok⟩,cost⟩ := h.2.2.2.1 _ _ _ atPos
  have m : a ∈ locate w r := by rw [whereAt];simp
  obtain ⟨j,f⟩ := List.mem_filter.mp m
  obtain ⟨_,time,cut,debt,_,persons,pos⟩ := ident
  have same : (r.payer,r.payee)=(a.history.file.creditor,a.history.e.claim.debtor) := persons
  obtain ⟨z,live⟩ := acceptedBasis h
  have ⟨law,_,reg⟩ := Inbox.rightsAtCost live j
  have g' : Supported (atRow a.history pre r) d.question.plan (right d w a)
      r.payee r.payer n l := g
  have allow := g'.2.2.1
  have why := (law.2.mp (reg.mp allow).1).1
  have after := (subtract _ _ _ _ _ _ _ _ g' ok).1
  exact ⟨once,key,ln,pos,a,j,(beq_iff_eq ..).mp f,(Prod.mk.inj same).2,(Prod.mk.inj same).1,
    debt,time,cut,cost,allow,why,n,l,(assess_iff ..).mpr g',g'.2.2.2.2.2.2.2.2,ok,
    (assess_iff ..).mpr after⟩

theorem beforeReceipt (h : Law d ns w) {pre post : List Cash} {r : Cash}
    (atPos : d.prior.payouts=pre++r::post) (no : old d pre r=some .noReceipt) :
    priorExpense d r=0 ∧ d.question.plan.trigger=.filing1239 ∧
    ∃ a ∈ w.plan.course, Series.origin a=r.source ∧
      (atRow a.history pre r).pick d.question.plan.election=some .repeatRegress ∧
      ∃ doc ∈ a.history.file.documents,
        (Moment.mk doc.filing.day doc.filing.order).earlier (atEvent r.event)=true ∧
        doc.valid .checkBalance=true ∧ doc.filing.amount=a.history.e.claim.limit := by
  have k := (h.2.2.2.1 pre r post atPos).2.1
  simp [matchesCost,no] at k
  obtain ⟨_,_,_,_,a,j,origin,_,_,_,_,_,cash,_,_,n,l,g,_⟩ := rowEvidence h atPos
  obtain ⟨pick,_,_,_,_,cause,_⟩ := (assess_iff ..).mp g
  rw [k] at cash
  refine ⟨k,?_⟩
  cases e : d.question.plan.trigger <;> rw [e, Cause] at cause
  · obtain ⟨_,doc,m,v,b⟩ := cause
    obtain ⟨t,u⟩ := List.mem_filter.mp m
    exact ⟨rfl,a,j,origin,pick,doc,t,u,v,b⟩
  all_goals simp [cash] at cause

theorem noSubstitution (h : Law d ns w) {pre post : List Cash} {r : Cash}
    (atPos : d.prior.payouts=pre++r::post) (no : early (old d pre r)=true) :
    ∃ l, (ns.filter fun x => x.row.id==r.id)=[⟨r,l⟩] ∧ Names d r l := by
  rcases (h.2.2.2.1 _ _ _ atPos).1 with ⟨g,_⟩|⟨_,_,v⟩
  · rw [g] at no; contradiction
  · exact v

theorem openAmount (h : Law d ns w) (m : x ∈ (settled d w).items)
    (v : d.question.plan.trigger=.receipt1238) (a c) :
    title d x=some ⟨a,c,none⟩ ↔ a=d.terms.original ∧ c=d.terms.creditor ∧
      0<expense d.book x.event.source ∧ expense d.book x.event.source<x.expense := by
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
  change _ ↔ a=(basis d).terms.original ∧ c=(basis d).terms.creditor ∧
    0<expense (basis d).book y.event.source ∧ expense (basis d).book y.event.source<y.expense
  rw [←ReimbursementCost.open_iff (prior h) j v a c]
  cases e : y.event.decision <;> simp [title,post,e]



theorem together_iff (h : Law d ns w) (v : Rule) (ps : List Part) :
    together v (settled d w) ps=true ↔ Inbox.Only.Permitted d.question (settled d w) ps := by
  have ne : (!ps.isEmpty)=true ↔ ps≠[] := by cases ps <;> simp [List.isEmpty]
  rw [together,Bool.and_eq_true,ne,List.all_eq_true,Inbox.Only.Permitted]
  apply and_congr_right
  intro _
  constructor
  · intro yes p m
    obtain ⟨pos,_,e⟩ := (Inbox.Only.marked ..).mp (yes p m)
    obtain ⟨y,a,c,n,l,k,g,i,j,old,_,z⟩ := (Inbox.Only.permit ..).mp e
    have law := (debtor_iff h (Inbox.Only.member k).1 ..).mp old
    have u : a=p.fromDebtor := law.2.2.2.2.2.2.1.trans i.symm
    have b : c=p.against := law.2.2.2.2.2.2.2.1.trans j.symm
    subst a c
    exact ⟨pos,g,y,n,l,k,law,z ▸ Nat.le_add_right _ _⟩
  · intro yes p m
    obtain ⟨pos,what,y,n,l,k,g,le⟩ := yes p m
    exact (Inbox.Only.marked ..).mpr ⟨pos,_,(Inbox.Only.permit ..).mpr
      ⟨y,p.fromDebtor,p.against,n,l,k,what,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.1,
       (debtor_iff h (Inbox.Only.member k).1 ..).mpr g,
       Nat.lt_of_lt_of_le pos (Inbox.Only.own m),Nat.add_sub_of_le le⟩⟩

theorem noDouble (h : Law d ns w) {v : Rule} {ps : List Part}
    (ok : together v (settled d w) ps=true) {p} (m : p ∈ ps) :
    ∃ y, Inbox.Only.Unique (settled d w) p.origin y ∧
      y.direct+back d p.origin+Inbox.Only.total p.origin ps ≤ y.expense ∧
      (d.question.plan.trigger=.proportional →
       back d p.origin+Inbox.Only.total p.origin ps ≤ expense d.book p.origin) := by
  obtain ⟨_,_,y,n,r,k,g,le⟩ := ((together_iff h v ps).mp ok).2 p m
  obtain ⟨j,e⟩ := Inbox.Only.member k
  obtain ⟨_,_,z,cap,_,cond⟩ := limits h j ((debtor_iff h j ..).mpr g)
  rw [e] at z cond
  refine ⟨y,k,?_,?_⟩
  · omega
  · intro t; have := cond (Or.inr (Or.inl t));omega

theorem twoSources (h : Law d ns w) {v : Rule} {ps : List Part}
    (ok : together v (settled d w) ps=true) {p q} (j : p ∈ ps) (k : q ∈ ps)
    (ne : p.origin≠q.origin) :
    ∃ x y, Inbox.Only.Unique (settled d w) p.origin x ∧ Inbox.Only.Unique (settled d w) q.origin y ∧
      x≠y ∧ back d p.origin+Inbox.Only.total p.origin ps +
        (back d q.origin+Inbox.Only.total q.origin ps) ≤ x.expense+y.expense := by
  obtain ⟨x,a,b,_⟩ := noDouble h ok j
  obtain ⟨y,c,e,_⟩ := noDouble h ok k
  refine ⟨x,y,a,c,?_,by omega⟩
  rintro rfl
  exact ne ((Inbox.Only.member a).2.symm.trans (Inbox.Only.member c).2)





def Threshold (b : Common.History) (v : FilingReview.Reading) (amount : Nat) :=
  (v=.filing1239 ∧ b.filedFully=true ∧ b.returned+amount≤b.e.claim.limit) ∨
  (0<b.file.received ∧
    ((v=.proportional ∧ b.returned+amount≤b.file.received) ∨
     (v=.firstReceipt ∧ b.returned+amount≤b.e.claim.limit)))

theorem threshold_iff (b : Common.History) (v : FilingReview.Reading) (amount : Nat)
    (lt : b.file.received<b.e.claim.limit) :
    (∃ n, (v=.filing1239 → b.e.act=.yes) ∧ Cause b.file v b.e.claim.limit n ∧
        b.returned+amount≤n) ↔ Threshold b v amount := by
  cases v <;> simp [Threshold,Cause,Nat.ne_of_lt lt,History.filedFully,
    FilingReview.Report.fullFiling,List.any_eq_true,and_assoc,and_comm,and_left_comm]
  exact ⟨fun ⟨_,h,e,p⟩ => ⟨e ▸ h,p⟩,fun ⟨h,p⟩ => ⟨_,h,rfl,p⟩⟩

theorem timing_iff (d : Dossier) (pre : List Cash) (r : Cash) (h : Common.History) (p : Rights)
    (lt : (atRow h pre r).file.received<h.e.claim.limit) :
    let b := atRow h pre r
    let o := opening d pre b
    CanPay d pre r h p ↔
      Pathway.Identified o d.packet.asOf (Pathway.initial o) (step r) ∧
      b.pick d.question.plan.election=some .repeatRegress ∧
      p.regress=true ∧ b.cash.fromCreditor=0 ∧ b.file.received=b.actual.paid ∧
      Threshold b d.question.plan.trigger r.amount := by
  let b := atRow h pre r
  change b.file.received<b.e.claim.limit at lt
  dsimp only
  rw [←threshold_iff b _ _ lt]
  constructor
  · rintro ⟨i,n,l,g,le⟩
    change Supported b d.question.plan p r.payee r.payer n l at g
    obtain ⟨el,t,f,y,k,c,_,_,z⟩ := g
    obtain ⟨_,zero,paid,_⟩ := (ReturnToDebtor.cashOnly b p).mp ⟨t,f,y⟩
    exact ⟨i,el,f,zero,paid,n,k,c,Nat.le_trans (Nat.add_le_add_left le _) (Nat.le_of_eq z)⟩
  · rintro ⟨i,el,f,zero,paid,n,k,c,le⟩
    have parties : (r.payer,r.payee)=(b.file.creditor,b.e.claim.debtor) := i.2.2.2.2.2.1
    have pay : b.file.received=b.actual.paid := paid
    obtain ⟨t,_,y⟩ := (ReturnToDebtor.cashOnly b p).mpr
      ⟨f,zero,pay,Nat.le_trans (Nat.le_of_eq pay.symm) (Nat.le_of_lt lt)⟩
    have l : b.returned+r.amount≤n := le
    have a := Nat.le_trans (Nat.le_add_right _ _) l
    refine ⟨i,n,n-b.returned,⟨el,t,f,y,k,c,(Prod.mk.inj parties).2,(Prod.mk.inj parties).1,
      Nat.add_sub_of_le a⟩,?_⟩
    exact Nat.le_sub_of_add_le (by rw [Nat.add_comm];exact l)



theorem reassess (h : Law d ns w) {a : Series.Entry} (j : a ∈ w.plan.course) :
    let r := back d (Series.origin a)
    let y := ReturnToDebtor.view d.packet d.question w.hearing a
    assess {a.history with returned:=r} d.question.plan (right d w a) =
      (post d y).event.decision := by
  let y := ReturnToDebtor.view d.packet d.question w.hearing a
  have x : y ∈ (table d w).items := List.mem_map.mpr ⟨a,j,rfl⟩
  obtain ⟨_,g⟩ := acceptedBasis h
  have ev := (Inbox.determined g j).2.2.2.1
  have zero : a.history.returned=0 := (basisMoney h x).1
  let r := back d (Series.origin a)
  change assess {a.history with returned:=r} d.question.plan (right d w a) =
    (post d y).event.decision
  rcases h.2.2.2.2 y x with z|⟨u,v,n,l,t,le⟩
  · change r=0 at z
    have same : {a.history with returned:=r}=a.history := by rw [z,←zero]
    rw [same]
    change assess a.history d.question.plan (Hearing.rights d.packet d.question w.hearing a)=_
    rw [ev]
    change y.event.decision=_
    unfold post
    change back d y.event.source=0 at z
    simp only [z,Nat.sub_zero]
    cases y.event.decision <;> rfl
  · have go : assess a.history d.question.plan (right d w a)=.due u v n l := ev.trans t
    obtain ⟨k,b,c,p,q,e,f,g,sum⟩ := (assess_iff ..).mp go
    rw [zero,Nat.zero_add] at sum
    subst n
    change r≤l at le
    simp only [post,t]
    exact (assess_iff ..).mpr ⟨k,b,c,p,q,e,f,g,Nat.add_sub_of_le le⟩

theorem sameDecision (h : Law d ns w) {a : Series.Entry} (j : a ∈ w.plan.course)
    {z u ys hearing plan b} (g : Inbox.Accepted (comparison d) d.packet d.question z u ys hearing plan)
    (m : b ∈ plan.course)
    (cash : b.history={a.history with returned:=back d (Series.origin a)})
    (rights : Hearing.rights d.packet d.question hearing b=right d w a) :
    (post d (ReturnToDebtor.view d.packet d.question w.hearing a)).event.decision=b.row.result := by
  have eq := (Inbox.determined g m).2.2.2.1
  rw [cash,rights] at eq
  exact (reassess h j).symm.trans eq

theorem fixedNote (h : Law d ns w) {r : Cash} (m : r ∈ d.prior.payouts)
    {x : Note} (pin : x ∈ ns) (key : x.row.id=r.id) : x.row=r := by
  have inside := h.1.2.2.2.2.2.2.1 x pin
  have hit : x.row ∈ d.prior.payouts.filter (fun a => a.id==r.id) :=
    List.mem_filter.mpr ⟨inside,(beq_iff_eq ..).mpr key⟩
  rw [(h.1.2.2.2.2.2.1 r m).2] at hit
  simpa using hit


theorem conditions_iff (d w a) :
    (conditionsAt d w a).retentionPossible=true ↔
    ∃ f, Extends a.history.e.file f ∧ f.noRetention=false := by
  simp [conditionsAt,List.any_eq_true,worlds_iff]

theorem grounds (h : Law d ns w) {a : Series.Entry} (j : a ∈ w.plan.course) :
    let c := conditionsAt d w a
    Extends c.evidence c.taken ∧
    MayClaim d.question.plan.notice c.taken a.row.rights ∧
    (c.permitted.regress=true ↔ a.row.rights.regress=true ∧
      (d.question.basis=.atExpense ∨ Inbox.Breach d.packet w.letters d.question.plan.notice.trigger)) ∧
    (c.permitted.regress=true → c.taken.noRetention=true ∧
      (c.evidence.noRetention=.yes ∨ c.evidence.noRetention=.unknown)) := by
  obtain ⟨_,g⟩ := acceptedBasis h
  have e := (Inbox.determined g j).1
  obtain ⟨law,_,perm⟩ := Inbox.rightsAtCost g j
  refine ⟨e,law,perm,fun p => ?_⟩
  have z := (law.2.mp (perm.mp p).1).1
  refine ⟨z,?_⟩
  have k := e.2.2.2.2.2.2.1
  rw [z] at k
  change a.history.e.file.noRetention=.yes ∨ a.history.e.file.noRetention=.unknown
  cases f : a.history.e.file.noRetention <;> simp [f,Evidence.allows] at k ⊢

theorem accounts_iff (d ns xs) : xs ∈ (review d ns).accounts ↔
    ∃ w, Law d ns w ∧ (settled d w).items.map (account d)=xs := by
  change xs ∈ (review d ns).accepted.map (fun w => (settled d w).items.map (account d)) ↔ _
  simp only [List.mem_map,accepted_iff]



theorem atRisk (h : Law d ns w) (m : x ∈ (settled d w).items)
    {a c n r u} (due : title d x=some ⟨a,c,some ⟨n,r,u⟩⟩) :
    (account d x).returned+r=n ∧
    (account d x).ahead≤u ∧ (u=0 ↔ n≤(account d x).charged) ∧
    (0<u → d.question.plan.trigger=.filing1239 ∨ d.question.plan.trigger=.firstReceipt) := by
  obtain ⟨g,v⟩ := (title_iff h m ..).mp due
  have cond := (limits h m ((debtor_iff h m ..).mpr g)).2.2.2.2.2
  have bal := g.2.2.2.2.2.2.2.2
  refine ⟨bal,?_,?_,?_⟩
  · simp only [account]; omega
  · simp only [account]; omega
  · intro pos
    have ne : ¬(d.question.plan.trigger=.receipt1238 ∨ d.question.plan.trigger=.proportional ∨
        d.question.plan.trigger=.fullReceipt) := fun a => by have := cond a;omega
    cases e : d.question.plan.trigger <;> simp [e] at ne ⊢

end Dogma.Repeat.ReturnBeforeExpense
