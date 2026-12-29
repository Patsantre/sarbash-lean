import Dogma.GiftProposalLedger




set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 18000
namespace Dogma.Repeat.GiftProposal
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense)
open ReturnBeforeExpense (post Item Limit table journal back basis)
open ReturnBeforeExpense.SurplusMap
open ReturnBeforeExpense.PaperTotal (focus revise finish)
open Inbox.Only (Part)
variable {c : Case} {z : Integrated.Report} {v : Variant}

theorem Run.due_iff (g : Run c z v) {x : ReturnToDebtor.View} (m : x ∈ (v.result c.d).items) (a k n r) :
    x.event.decision=.due a k n r ↔ ReturnBeforeExpense.SurplusMap.Right c.d v x a k n r := by
  have via {y} (j : y ∈ (table c.d v.base).items) (lim : Limit c.d y) :
      (post c.d y).event.decision=.due a k n r ↔
      ReturnToDebtor.claim (post c.d y) c.d.question.plan.trigger a k n r := by
    have align := g.reconciled.2.2.2.1 y j
    have zero : y.event.regained=0 := align.2.2.2.2.2.2.2.2
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp j
    have eq := Inbox.exactClaim g.opening h a k n (back c.d (ReturnToDebtor.view c.d.packet c.d.question v.base.hearing u).event.source+r)
    rw [ReturnBeforeExpense.adjust _ _ zero,← eq]
    rcases lim with b|⟨_,_,_,_,d,l⟩
    · cases f : (ReturnToDebtor.view c.d.packet c.d.question v.base.hearing u).event.decision <;>
        simp [post,f,b]
    · simp only [post,d,Outcome.due.injEq,Nat.sub_eq_iff_eq_add' l]
  cases v with
  | ordinary w =>
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    exact via j (g.terms.2.2 _ j)
  | paired t =>
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    have same := (ReturnBeforeExpense.PaperTotal.unchangedMoney c.d t y).1
    simp only [ReturnBeforeExpense.SurplusMap.Right,same]
    by_cases e : y.event.source=t.award.source
    · simp only [revise,if_pos e]
      exact ReturnBeforeExpense.PaperTotal.due_iff ..
    · simp only [revise,if_neg e]
      exact via j ((g.terms.2.2.2.2.2.2.1 y j).resolve_left e)



theorem Run.receipt (g : Run c z v) {x : ReturnToDebtor.View} (m : x ∈ (v.result c.d).items)
    {a k n r} (h : ReturnBeforeExpense.SurplusMap.Right c.d v x a k n r)
    (mode : c.d.question.plan.trigger=.receipt1238) :
    0 < x.event.received ∧ x.event.received=x.expense ∧ n=x.expense := by
  have normal (y : ReturnToDebtor.View) (q : ReturnToDebtor.claim y c.d.question.plan.trigger a k n r) :
      0 < y.event.received ∧ y.event.received=y.expense ∧ n=y.expense := by
    rw [mode] at q
    exact q.2.2.2.2.2.1
  cases v with
  | ordinary => exact normal _ h
  | paired t =>
    simp only [ReturnBeforeExpense.SurplusMap.Right] at h
    split at h
    · next key =>
      obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
      obtain ⟨src,_,got,_,_,_,cost,_⟩ := ReturnBeforeExpense.PaperTotal.unchangedMoney c.d t y
      rw [src] at key
      rw [got,cost]
      obtain ⟨u,memU,rfl⟩ := List.mem_map.mp j
      have mem : u ∈ focus t.base t.award.source :=
        List.mem_filter.mpr ⟨memU,(beq_iff_eq ..).mpr key⟩
      rw [g.terms.1] at mem
      have e : u=t.entry := by simpa using mem
      subst u
      have accrual := h.2.1
      simp [ReturnBeforeExpense.PaperTotal.Accrued,mode,Cause] at accrual
      exact ⟨accrual.2.1,accrual.2.2,accrual.1⟩
    · exact normal _ h


def outstanding (x : ReturnToDebtor.View) := x.expense - x.event.received

theorem Run.shortfall (g : Run c z v) {x : ReturnToDebtor.View} (m : x ∈ (v.result c.d).items) (u) :
    outstanding x=u ↔ ∃ e ∈ c.input.file.events, e.id=x.event.source ∧
      e.debt=c.input.file.terms.debt ∧ ReimbursementCost.face c.input.file.terms e=x.expense ∧
      expense c.input.file.book e.id + u = ReimbursementCost.face c.input.file.terms e := by
  obtain ⟨e,s,id,d,_,eq⟩ := (g.money m).2.2.2.2.2.1
  have le : x.event.received ≤ x.expense := by
    obtain ⟨y,j,a,b⟩ : ∃ y ∈ (table c.d v.base).items,
        x.event.received=y.event.received ∧ x.expense=y.expense := by
      cases v with
      | ordinary =>
        obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
        exact ⟨y,k,rfl,rfl⟩
      | paired t =>
        obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
        obtain ⟨_,_,p,_,_,_,q,_⟩ := ReturnBeforeExpense.PaperTotal.unchangedMoney c.d t y
        exact ⟨y,k,p,q⟩
    rw [a,b]
    have eqp := g.reconciled.2.2.2.1 y j
    have p : y.event.received=y.event.paid :=
      eqp.2.2.2.2.2.2.1.trans eqp.2.2.2.2.2.2.2.1.symm
    rw [p]
    obtain ⟨a,memA,rfl⟩ := List.mem_map.mp j
    obtain ⟨_,_,_,z,no⟩ := Inbox.determined g.opening memA
    exact (Pair.limit _ _ _ (by rw [z]; exact no)).1
  rw [outstanding,Nat.sub_eq_iff_eq_add' le]
  constructor
  · intro h
    exact ⟨e,s,id,d,eq,by rw [id,←(g.money m).1,←h]; exact eq.symm⟩
  · rintro ⟨e,_,i,_,n,p⟩
    rw [i,n,←(g.money m).1] at p
    exact p.symm




structure Holding where
  source : EventId
  lawful : Nat
  deriving DecidableEq, Repr

abbrev Ground := Option Holding

def held (h : Ground) (j : EventId) :=
  match h with
  | some b => if b.source=j then b.lawful else 0
  | none => 0



def fitsGround (h : Ground) (t : Inbox.Result) :=
  h.all (fun b => decide (0<b.lawful) && t.items.any (fun x => x.event.source==b.source)) &&
  t.items.all (fun x => decide (held h x.event.source < x.expense ∧
    held h x.event.source + x.event.regained ≤ x.expense))

def Within (h : Ground) (t : Inbox.Result) :=
  (∀ b, h=some b → 0<b.lawful ∧ ∃ x ∈ t.items, x.event.source=b.source) ∧
    ∀ x ∈ t.items, held h x.event.source < x.expense ∧
      held h x.event.source + x.event.regained ≤ x.expense

theorem fitsGround_iff (h t) : fitsGround h t=true ↔ Within h t := by
  cases h <;> simp [fitsGround,Within,Option.all,List.all_eq_true,List.any_eq_true,and_assoc]



def net (h : Ground) (x : ReturnToDebtor.View) :=
  let o := match x.event.decision with
    | .due a k n _ =>
      let f := min n (x.expense - held h x.event.source)
      Outcome.due a k f (f - x.event.regained)
    | other => other
  {x with event:={x.event with decision:=o}}

def adjust (h : Ground) (t : Inbox.Result) :=
  {t with items:=t.items.map (net h)}

def Due (c : Case) (v : Variant) (h : Ground) (x : ReturnToDebtor.View) (a k n r : Nat) :=
  (∃ m l, ReturnBeforeExpense.SurplusMap.Right c.d v x a k m l ∧
    n=min m (x.expense-held h x.event.source)) ∧
  back c.input.file x.event.source + r = n

variable {h : Ground} {x : ReturnToDebtor.View}

theorem Run.balance (g : Run c z v) (m : x ∈ (v.result c.d).items)
    {a k n r} (p : ReturnBeforeExpense.SurplusMap.Right c.d v x a k n r) :
    x.event.regained+r=n := by
  cases v with
  | ordinary => exact p.2.2.2.2.2.2.2.2
  | paired t =>
    simp only [ReturnBeforeExpense.SurplusMap.Right] at p
    split at p
    · next e =>
      rw [(g.money m).2.1,e]
      exact p.2.2.2.2
    · exact p.2.2.2.2.2.2.2.2

theorem Run.net_iff (g : Run c z v) (b : Within h (v.result c.d))
    (m : x ∈ (v.result c.d).items) (a k n r : Nat) :
    (net h x).event.decision=.due a k n r ↔ Due c v h x a k n r := by
  have ub := (b.2 x m).2
  simp only [Due,←g.due_iff m,←(g.money m).2.1]
  cases e : x.event.decision with
  | due d l u f =>
    have eq := g.balance m ((g.due_iff m ..).mp e)
    have le : x.event.regained ≤ min u (x.expense - held h x.event.source) := by omega
    simp only [net,e,Outcome.due.injEq,Nat.sub_eq_iff_eq_add' le]
    constructor
    · rintro ⟨rfl,rfl,rfl,t⟩
      exact ⟨⟨_,_,⟨rfl,rfl,rfl,rfl⟩,rfl⟩,t.symm⟩
    · rintro ⟨⟨_,_,⟨rfl,rfl,rfl,rfl⟩,rfl⟩,t⟩
      exact ⟨rfl,rfl,rfl,t.symm⟩
  | _ => simp [net,e]

theorem Run.full_iff (g : Run c z v) (b : Within h (v.result c.d))
    (m : x ∈ (v.result c.d).items) (mode : c.d.question.plan.trigger=.receipt1238)
    (a k n r : Nat) :
    (net h x).event.decision=.due a k n r ↔
    (∃ l, ReturnBeforeExpense.SurplusMap.Right c.d v x a k x.expense l) ∧
    expense c.input.file.book x.event.source=x.expense ∧
    held h x.event.source+n=x.expense ∧ back c.input.file x.event.source+r=n := by
  rw [g.net_iff b m]
  have ub := (b.2 x m).1
  constructor
  · rintro ⟨⟨u,l,s,eq⟩,e⟩
    obtain ⟨_,t,rfl⟩ := g.receipt m s mode
    exact ⟨⟨l,s⟩,(g.money m).1.symm.trans t,by omega,e⟩
  · rintro ⟨⟨l,s⟩,_,eq,e⟩
    exact ⟨⟨_,l,s,by omega⟩,e⟩



theorem Run.paper_iff (g : Run c z v) (b : Within h (v.result c.d))
    {key} (named : c.paper=some key) (mode : c.d.question.plan.trigger=.filing1239) :
    ∃ p ∈ c.input.file.prior.documents, p.key=key ∧ ∃ a : Series.Entry,
      ReturnBeforeExpense.PaperTotal.Indexed c.d a.history p ∧
      (∃ y ∈ (v.result c.d).items, y.event.source=p.filing.source ∧
        y.expense=a.history.e.claim.limit ∧ y.event.elected=some .repeatRegress) ∧
      ∀ y ∈ (v.result c.d).items, y.event.source=p.filing.source →
      ∀ d k n r, (net h y).event.decision=.due d k n r ↔
        d=a.history.e.claim.debtor ∧ k=a.history.file.creditor ∧
        n=min p.filing.amount (y.expense-held h p.filing.source) ∧
        back c.input.file p.filing.source+r=n := by
  have law := g.form
  rw [Measure,named] at law
  obtain ⟨p,mem,a,_,keyEq,_,loc,idx,act,fit,eq⟩ := law
  refine ⟨p,mem,keyEq,a,idx,?_,?_⟩
  · have ma : a ∈ focus v.base p.filing.source := by rw [loc]; exact .head _
    let y := ReturnToDebtor.view c.d.packet c.d.question v.base.hearing a
    have j : y ∈ (table c.d v.base).items :=
      List.mem_map.mpr ⟨a,(List.mem_filter.mp ma).1,rfl⟩
    have same : y.event.source=p.filing.source := idx.2.1.symm
    rw [eq]
    refine ⟨_,List.mem_map.mpr ⟨_,j,rfl⟩,?_⟩
    simp only [revise,ReturnBeforeExpense.PaperTotal.unit,same,if_true]
    exact ⟨same,rfl,True.intro⟩
  intro y row src d k n r
  rw [g.net_iff b row,Due,src]
  let t := ReturnBeforeExpense.PaperTotal.unit p.filing.source p
  have vis : ReturnBeforeExpense.PaperTotal.Visible a.history t :=
    ⟨act,idx.2.2.2.2.2.2.2.2,fun _ z => nomatch z⟩
  have bound : back c.d p.filing.source ≤ p.filing.amount := by
    rcases fit.2.2.2.1 with e|⟨u,ac,le⟩
    · change back c.d p.filing.source=0 at e
      rw [e]; exact Nat.zero_le _
    · rw [ReturnBeforeExpense.PaperTotal.Accrued,mode,if_pos rfl] at ac
      exact Nat.le_trans le (Nat.le_of_eq ac.2.symm)
  have right (u l) :
      ReturnBeforeExpense.SurplusMap.Right c.d v y d k u l ↔
        p.filing.amount=u ∧ d=a.history.e.claim.debtor ∧ k=a.history.file.creditor ∧
        back c.d p.filing.source+l=u := by
    rw [eq]
    change (if y.event.source=p.filing.source then _ else _) ↔ _
    rw [if_pos src,ReturnBeforeExpense.PaperTotal.RightAt]
    refine ⟨fun q => ⟨?_,q.2.2⟩,fun q => ⟨fit.2.2.1,?_,q.2⟩⟩
    · have ac := q.2.1
      rw [ReturnBeforeExpense.PaperTotal.Accrued,mode,if_pos rfl] at ac
      exact ac.2
    · rw [ReturnBeforeExpense.PaperTotal.Accrued,mode,if_pos rfl]
      exact ⟨vis,q.1⟩
  simp only [right]
  constructor
  · rintro ⟨⟨_,_,⟨rfl,ad,ak,_⟩,nm⟩,bal⟩
    exact ⟨ad,ak,nm,bal⟩
  · rintro ⟨ad,ak,nm,bal⟩
    exact ⟨⟨_,_,⟨rfl,ad,ak,Nat.add_sub_of_le bound⟩,nm⟩,bal⟩



structure Account where
  own : List Balance
  result : Inbox.Result
  deriving Repr, DecidableEq

def accounts (c : Case) (h : Ground) :=
  ((runs c).filter fun p => fitsGround h (p.2.result c.d)).map fun p =>
    Account.mk (balances c.d p.1) (adjust h (p.2.result c.d))

structure Report where
  request : Case
  original : GiftLedger.Separated.Output
  ground : Ground
  conditional : List Account
  direct : List Account

def read (c : Case) (h : Ground := none) : Report :=
  let o := GiftLedger.Separated.Gross.read c.input c.facts
  let ts := accounts c h
  ⟨c,o,h,ts,if GiftLedger.Separated.exactRows c.input.file && o.raw.toOption.isSome
    then ts else []⟩

theorem preserved (c h) :
    (read c h).request=c ∧ (read c h).ground=h ∧
    (read c h).original.original=c.input ∧ (read c h).original.events=journal c.input.file ∧
    (read c h).original.raw=Integrated.evaluate (actual c.input.file) strict ∧
    (read c h).original=GiftLedger.Separated.Gross.read c.input c.facts :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem accounts_iff (c h a) :
    a ∈ (read c h).conditional ↔ ∃ z v, Run c z v ∧ Within h (v.result c.d) ∧
      a.own=balances c.d z ∧ a.result=adjust h (v.result c.d) := by
  change a ∈ accounts c h ↔ _
  rw [accounts,List.mem_map]
  constructor
  · rintro ⟨⟨z,v⟩,j,rfl⟩
    obtain ⟨g,b⟩ := List.mem_filter.mp j
    exact ⟨z,v,(runs_iff ..).mp g,(fitsGround_iff ..).mp b,rfl,rfl⟩
  · cases a
    rintro ⟨z,v,g,b,rfl,rfl⟩
    exact ⟨(z,v),List.mem_filter.mpr ⟨(runs_iff ..).mpr g,(fitsGround_iff ..).mpr b⟩,rfl⟩

theorem direct_iff (c h a) :
    a ∈ (read c h).direct ↔ GiftLedger.Separated.Direct c.input.file ∧
      (∃ y, Integrated.Recorded (actual c.input.file) y ∧ y.passes strict=true) ∧
      a ∈ (read c h).conditional := by
  rw [←GiftLedger.Separated.exactRows_iff]
  simp only [←Integrated.graph,read,(GiftLedger.Separated.Gross.original c.input c.facts).2.2.1]
  cases GiftLedger.Separated.exactRows c.input.file <;>
    cases Integrated.evaluate (actual c.input.file) strict <;> simp [Except.toOption]



structure Claim where
  source : EventId
  debtor : Life.Person
  creditor : Life.Person
  nominal : Nat
  left : Nat

def States (a : Account) (q : Claim) :=
  ∃ x ∈ a.result.items, x.event.source=q.source ∧
    x.event.decision=.due q.debtor q.creditor q.nominal q.left

theorem joint_iff (c h bs qs) :
    (∃ a ∈ (read c h).conditional, a.own=bs ∧ ∀ q ∈ (qs : List Claim), States a q) ↔
    ∃ z v, Run c z v ∧ Within h (v.result c.d) ∧ balances c.d z=bs ∧
      ∀ q ∈ qs, ∃ x ∈ (v.result c.d).items, x.event.source=q.source ∧
        Due c v h x q.debtor q.creditor q.nominal q.left := by
  constructor
  · rintro ⟨a,m,own,all⟩
    obtain ⟨z,v,g,b,u,d⟩ := (accounts_iff ..).mp m
    refine ⟨_,_,g,b,u.symm.trans own,?_⟩
    intro q j
    obtain ⟨y,k,s,p⟩ := all q j
    rw [d] at k
    obtain ⟨x,l,rfl⟩ := List.mem_map.mp k
    exact ⟨x,l,s,(g.net_iff b l ..).mp p⟩
  · rintro ⟨z,v,g,b,u,all⟩
    refine ⟨⟨_,_⟩,(accounts_iff ..).mpr ⟨z,v,g,b,rfl,rfl⟩,u,?_⟩
    intro q j
    obtain ⟨x,l,s,p⟩ := all q j
    exact ⟨_,List.mem_map.mpr ⟨_,l,rfl⟩,s,(g.net_iff b l ..).mpr p⟩

def permits (c : Case) (h : Ground) (ps : List Part) (rule := Inbox.Only.Rule.object) :=
  (read c h).conditional.any fun a => Inbox.Only.together rule a.result ps

def Admissible (c : Case) (h : Ground) (v : Variant) (ps : List Part) :=
  ps ≠ [] ∧ ∀ p ∈ ps,
    0<p.amount ∧ p.what=.restitution ∧
    ∃ x ∈ (v.result c.d).items,
      Inbox.Only.Unique (adjust h (v.result c.d)) p.origin (net h x) ∧
      p.fromDebtor=x.debtor ∧ p.against=x.creditor ∧
      ∃ a k n r, Due c v h x a k n r ∧ Inbox.Only.total p.origin ps ≤ r

theorem Run.together_iff (g : Run c z v) (b : Within h (v.result c.d)) (rule ps) :
    Inbox.Only.together rule (adjust h (v.result c.d)) ps=true ↔ Admissible c h v ps := by
  have ne (l : List Part) : (!l.isEmpty)=true ↔ l≠[] := by cases l <;> simp [List.isEmpty]
  simp only [Inbox.Only.together,Bool.and_eq_true,ne,List.all_eq_true,Inbox.Only.marked,
    Inbox.Only.permit,Admissible]
  apply and_congr_right
  intro _
  constructor
  · intro all p j
    obtain ⟨pos,_,y,a,k,n,r,u,obj,d,cr,eq,_,l⟩ := all p j
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp (Inbox.Only.member u).1
    exact ⟨pos,obj,x,m,u,d,cr,a,k,n,r,(g.net_iff b m ..).mp eq,
      Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq l)⟩
  · intro all p j
    obtain ⟨pos,obj,x,m,u,d,cr,a,k,n,r,law,l⟩ := all p j
    exact ⟨pos,r-Inbox.Only.total p.origin ps,net h x,a,k,n,r,u,obj,d,cr,
      (g.net_iff b m ..).mpr law,Nat.lt_of_lt_of_le pos (Inbox.Only.own j),
      Nat.add_sub_of_le l⟩

theorem permits_iff (c h ps rule) :
    permits c h ps rule=true ↔ ∃ z v, Run c z v ∧ Within h (v.result c.d) ∧
      Admissible c h v ps := by
  rw [permits,List.any_eq_true]
  constructor
  · rintro ⟨a,m,ok⟩
    obtain ⟨z,v,g,b,_,d⟩ := (accounts_iff ..).mp m
    rw [d] at ok
    exact ⟨z,v,g,b,(g.together_iff b ..).mp ok⟩
  · rintro ⟨z,v,g,b,t⟩
    exact ⟨⟨_,_⟩,(accounts_iff ..).mpr ⟨z,v,g,b,rfl,rfl⟩,(g.together_iff b ..).mpr t⟩

theorem noDouble {ps rule} (ok : permits c h ps rule=true) :
    ∃ z v, Run c z v ∧ ∀ p ∈ ps, p.what=.restitution ∧
      p.fromDebtor=c.input.file.terms.original ∧ p.against=c.input.file.terms.creditor ∧
      p.origin ∉ ids c.d z ∧ ∃ x ∈ (v.result c.d).items, x.event.source=p.origin ∧
      held h p.origin + back c.input.file p.origin + Inbox.Only.total p.origin ps ≤ x.expense := by
  obtain ⟨z,v,g,b,_,all⟩ := (permits_iff ..).mp ok
  refine ⟨z,v,g,?_⟩
  intro p j
  obtain ⟨_,obj,x,m,u,d,cr,_,_,n,r,⟨⟨l,_,_,bound⟩,eq⟩,le⟩ := all p j
  have src : x.event.source=p.origin := (Inbox.Only.member u).2
  obtain ⟨_,_,_,deb,cred,_,apart⟩ := g.money m
  have lim := (b.2 x m).1
  rw [src] at apart lim bound eq
  exact ⟨obj,d.trans deb,cr.trans cred,apart,x,m,src,by omega⟩

end Dogma.Repeat.GiftProposal
