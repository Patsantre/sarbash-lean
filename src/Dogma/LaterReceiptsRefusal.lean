import Dogma.LaterReceiptsSheets
import Dogma.PaperInterval





set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts
open Receipt Later Redress Redress.Cooperate

inductive Scope where | own | carry
  deriving Repr, DecidableEq

structure Protest where
  denial : Denial
  original : Option Key
  lifted : Option Moment
  deriving Repr, DecidableEq

structure Offer where
  act : Item Delivery
  site : Nat
  rules : List Standard.Rule
  correctTime : Bool
  ready : Bool
  policy : Instalments.Policy
  ended : Option Moment
  papers : Documents
  protest : Option Protest
  reply : Option Reply
  deriving Repr, DecidableEq

structure Input where
  ledger : Ledger
  prior : Option Protest
  offer : Option Offer
  deriving Repr, DecidableEq

def beforeEnd (t : Moment) (stop : Option Moment) := stop.all (t.earlier ·)

theorem beforeEnd_iff (t stop) :
    beforeEnd t stop = true ↔ ∀ u, stop = some u → t.earlier u = true := by
  cases stop <;> simp [beforeEnd,Option.all]



def identifies (f : File) (b : Bond) (t : Moment) (docs : Documents) (p : Protest) :=
  p.original == docs.original.map DebtPaper.number &&
  docs.original.all (fun d => f.deal.issue.time.through d.atTime && relates b d t)

def Identifies (f : File) (b : Bond) (t : Moment) (docs : Documents) (p : Protest) :=
  p.original = docs.original.map DebtPaper.number ∧
    ∀ d, docs.original = some d → f.deal.issue.time.through d.atTime = true ∧ Issued b d t

theorem identifies_iff (f b t docs p) :
    identifies f b t docs p = true ↔ Identifies f b t docs p := by
  cases g : docs.original <;> simp [identifies,Identifies,g,Option.all,issued_iff]


def hadGround (v : When) (s : Scene) (r : Report) (d : Denial) :=
  r.duty.need.forAct d.act ||
    (v == .ongoing && later s && s.ask.any (fun q => q.whenAt.through d.address.whenAt))

def Ground (v : When) (s : Scene) (r : Report) (d : Denial) :=
  r.duty.need.forAct d.act = true ∨
  v = .ongoing ∧ LaterRequest s ∧ ∃ q, s.ask = some q ∧ q.whenAt.through d.address.whenAt = true

theorem ground_iff (v s r d) : hadGround v s r d = true ↔ Ground v s r d := by
  cases k : s.ask <;> simp [hadGround,Ground,later_iff,k,Option.any,and_assoc]

def continuing (v : When) (a : Ledger) (x : Book) (p : Protest) :=
  beforeEnd a.file.cut p.lifted && (a.entries.zip x.reports).any fun z =>
    let s := Series.context a.file z.1 z.2
    identifies a.file x.base z.1.paid.time z.1.papers p &&
    addressed s p.denial.address && hadGround v s z.2 p.denial &&
    (pending v a x.base z.1 z.2).forAct p.denial.act

def Continuing (v : When) (a : Ledger) (x : Book) (p : Protest) :=
  (∀ u, p.lifted = some u → a.file.cut.earlier u = true) ∧
  ∃ e r, (e,r) ∈ a.entries.zip x.reports ∧
    Identifies a.file x.base e.paid.time e.papers p ∧
    Directed (Series.context a.file e r) p.denial.address ∧
    Ground v (Series.context a.file e r) r p.denial ∧
    (pending v a x.base e r).forAct p.denial.act = true

theorem continuing_iff (v a x p) :
    continuing v a x p = true ↔ Continuing v a x p := by
  simp only [continuing,Continuing,Bool.and_eq_true,List.any_eq_true,beforeEnd_iff,
    identifies_iff,addressed_iff,ground_iff,and_assoc]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨e,r⟩,m,k⟩; exact ⟨e,r,m,k⟩
  · rintro ⟨e,r,m,k⟩; exact ⟨(e,r),m,k⟩

theorem previous_payment {v a x p} (ok : Sound a x) (k : continuing v a x p = true) :
    (status v a x).confirm = true ∧
    ∃ e ∈ a.entries, e.paid.uid = p.denial.address.event ∧ Qualifies x.base e.paid ∧
      e.paid.time.through p.denial.address.whenAt = true ∧
      p.denial.address.whenAt.through a.file.cut = true := by
  obtain ⟨_,e,r,m,_,d,_,g⟩ := (continuing_iff ..).mp k
  obtain ⟨i,_,ys,j⟩ := row ok.1.2.1 m
  have base := Option.some.inj (((origin_iff ..).mpr j.1.1).symm.trans
    ((origin_iff ..).mpr ok.1.1))
  have q := (j.1.2.1.2 _ (includesLast (history a.file ys e))).1
  refine ⟨(outstanding_iff ..).mpr ⟨e,r,m,?_⟩,e,i,d.2.1.symm,base ▸ q,
    d.2.2.2.2.1,d.2.2.2.2.2⟩
  cases h : p.denial.act <;> simp [h,Need.forAct,Series.anyOpen] at g ⊢ <;> simp [g]



def tender (a : Ledger) (x : Book) (o : Offer) : Portion.Tender :=
  ⟨x.base,o.rules,a.entries.map Entry.paid,⟨o.act,o.site,false⟩,o.correctTime,
    (o.protest.map (fun p => p.denial.address.whenAt)).getD o.act.time,
    a.file.cut,o.protest.bind Protest.lifted,o.ready,false,o.policy⟩

def standing (a : Ledger) (x : Book) (o : Offer) :=
  let t := tender a x o
  Portion.presented t && a.file.deal.issue.time.earlier o.act.time &&
    a.file.deal.issue.uid != o.act.uid && a.file.deal.terms.all (fun c => c.uid != o.act.uid) &&
    Portion.paidFirst t == total a.entries && beforeEnd a.file.cut o.ended

def Standing (a : Ledger) (x : Book) (o : Offer) :=
  let t := tender a x o
  Portion.Related t ∧ o.correctTime = true ∧ o.act.time.through a.file.cut = true ∧
  Standard.Allowed .alternative o.rules o.site ∧ a.file.deal.issue.time.earlier o.act.time = true ∧
  a.file.deal.issue.uid ≠ o.act.uid ∧ (∀ c, a.file.deal.terms = some c → c.uid ≠ o.act.uid) ∧
  Portion.paidFirst t = total a.entries ∧ (∀ u, o.ended = some u → a.file.cut.earlier u = true)

theorem standing_iff (a x o) : standing a x o = true ↔ Standing a x o := by
  have q : a.file.deal.terms.all (fun c => c.uid != o.act.uid) = true ↔
      ∀ c, a.file.deal.terms = some c → c.uid ≠ o.act.uid := by
    cases a.file.deal.terms <;> simp [Option.all]
  simp only [standing,Standing,Portion.presented,Bool.and_eq_true,q,Portion.clear_iff,
    beq_iff_eq,bne_iff_ne,Standard.correct_iff,beforeEnd_iff,and_assoc]
  rfl

def request (a : Ledger) (o : Offer) (p : Protest) : Portion.Request :=
  ⟨o.papers.request.filter (fun q => a.file.deal.issue.time.through q.whenAt),
   o.papers.original,o.papers.available,some p.denial,o.reply⟩



def ownRefusal (a : Ledger) (x : Book) (o : Offer) :=
  o.protest.any fun p =>
    identifies a.file x.base o.act.time o.papers p &&
    p.original.all (fun k => decide (k ∉ numbers a x)) &&
    refused (Portion.checked (tender a x o) (request a o p)) a.file.mode

def OwnRefusal (a : Ledger) (x : Book) (o : Offer) :=
  ∃ p, o.protest = some p ∧ Identifies a.file x.base o.act.time o.papers p ∧
    (∀ k, p.original = some k → k ∉ numbers a x) ∧
    Denied (Portion.checked (tender a x o) (request a o p)) a.file.mode

theorem own_iff (a x o) : ownRefusal a x o = true ↔ OwnRefusal a x o := by
  have key (p : Protest) :
      p.original.all (fun k => decide (k ∉ numbers a x)) = true ↔
      ∀ k, p.original = some k → k ∉ numbers a x := by
    cases p.original <;> simp [Option.all]
  cases m : o.protest <;> simp [ownRefusal,OwnRefusal,m,Option.any,identifies_iff,key,
    refused_iff,and_assoc]
  next p => cases p.original <;> simp [Option.all]


def priorOpen (v : When) (i : Input) (x : Book) :=
  i.prior.any (continuing v i.ledger x)

def newOpen (i : Input) (x : Book) :=
  i.offer.any fun o => standing i.ledger x o && ownRefusal i.ledger x o

def carry (v : When) (i : Input) (x : Book) (o : Offer) :=
  i.prior.any fun p => continuing v i.ledger x p && p.denial.address.whenAt.earlier o.act.time

def Carried (v : When) (i : Input) (x : Book) (o : Offer) :=
  ∃ p, i.prior = some p ∧ Continuing v i.ledger x p ∧ p.denial.address.whenAt.earlier o.act.time = true

theorem carry_iff (v i x o) : carry v i x o = true ↔ Carried v i x o := by
  cases h : i.prior <;> simp [carry,Carried,h,Option.any,continuing_iff]



def relief (v : When) (w : Scope) (i : Input) (x : Book) : Option Delay.Part := do
  let o ← i.offer
  if standing i.ledger x o && o.ready &&
    (ownRefusal i.ledger x o || (w == .carry && carry v i x o))
  then some (Portion.rangeOf (tender i.ledger x o)) else none

def Protected (v : When) (w : Scope) (i : Input) (x : Book) (z : Delay.Part) :=
  ∃ o, i.offer = some o ∧ Standing i.ledger x o ∧ o.ready = true ∧
    (OwnRefusal i.ledger x o ∨ w = .carry ∧ Carried v i x o) ∧
    z = ⟨total i.ledger.entries,total i.ledger.entries + o.act.what.units⟩

theorem range_eq {a x o} (h : Standing a x o) :
    Portion.rangeOf (tender a x o) = ⟨total a.entries,total a.entries + o.act.what.units⟩ := by
  rw [Portion.rangeOf,h.2.2.2.2.2.2.2.1]
  rfl

theorem relief_iff (v w i x z) : relief v w i x = some z ↔ Protected v w i x z := by
  simp only [relief,Protected,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,standing_iff,own_iff,carry_iff,and_assoc]
  constructor
  · rintro ⟨o,h,g,r,m,k⟩; exact ⟨o,h,g,r,m,k.symm.trans (range_eq g)⟩
  · rintro ⟨o,h,g,r,m,k⟩; exact ⟨o,h,g,r,m,(range_eq g).trans k.symm⟩



def lateForOffer (v : When) (w : Scope) (c : Cause) (i : Input) (x : Book) :=
  (relief v w i x).isSome || (c == .special && newOpen i x)



structure Result where
  account : Active.Status
  previous : Bool
  fresh : Bool
  creditorLate : Bool
  protectedPart : Option Delay.Part
  deriving Repr, DecidableEq

def decideAt (v : When) (w : Scope) (c : Cause) (i : Input) (x : Book) : Result :=
  ⟨status v i.ledger x,priorOpen v i x,newOpen i x,
    lateForOffer v w c i x,relief v w i x⟩

def evaluate (v : When) (w : Scope) (c : Cause) (i : Input) :=
  (register i.ledger).map (decideAt v w c i)

def Findings (v : When) (w : Scope) (c : Cause) (i : Input) (r : Result) :=
  Answer v i.ledger r.account ∧ ∃ x, Sound i.ledger x ∧
    (r.previous = true ↔ ∃ p, i.prior = some p ∧ Continuing v i.ledger x p) ∧
    (r.fresh = true ↔ ∃ o, i.offer = some o ∧ Standing i.ledger x o ∧ OwnRefusal i.ledger x o) ∧
    (r.creditorLate = true ↔ (∃ z, Protected v w i x z) ∨ c = .special ∧ r.fresh = true) ∧
    ∀ z, r.protectedPart = some z ↔ Protected v w i x z

theorem previous_iff (v i x) :
    priorOpen v i x = true ↔ ∃ p, i.prior = some p ∧ Continuing v i.ledger x p := by
  cases h : i.prior <;> simp [priorOpen,h,Option.any,continuing_iff]

theorem fresh_iff (i x) : newOpen i x = true ↔
    ∃ o, i.offer = some o ∧ Standing i.ledger x o ∧ OwnRefusal i.ledger x o := by
  cases h : i.offer <;> simp [newOpen,h,Option.any,standing_iff,own_iff]

theorem late_iff (v w c i x) : lateForOffer v w c i x = true ↔
    (∃ z, Protected v w i x z) ∨ c = .special ∧ newOpen i x = true := by
  simp only [lateForOffer,←relief_iff,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  cases relief v w i x <;> simp

theorem evaluate_iff (v w c i r) : evaluate v w c i = some r ↔ Findings v w c i r := by
  constructor
  · unfold evaluate
    cases h : register i.ledger with
    | none => simp
    | some x =>
      rintro ⟨⟩
      exact ⟨(answer_iff ..).mp (by rw [readAt,h]; rfl),x,(register_iff ..).mp h,
        previous_iff ..,fresh_iff ..,late_iff ..,relief_iff v w i x⟩
  · rintro ⟨a,x,h,p,n,d,t⟩
    have g := (register_iff ..).mpr h
    have money := (answer_iff ..).mpr a
    rw [readAt,g] at money
    have eq : status v i.ledger x = r.account := Option.some.inj money
    have eqP := Bool.eq_iff_iff.mpr ((previous_iff ..).trans p.symm)
    have eqN := Bool.eq_iff_iff.mpr ((fresh_iff ..).trans n.symm)
    rw [←eqN] at d
    have eqD := Bool.eq_iff_iff.mpr ((late_iff ..).trans d.symm)
    have eqT : relief v w i x = r.protectedPart := by
      simp only [←relief_iff] at t
      cases u : relief v w i x with
      | some z => exact ((t z).mpr u).symm
      | none =>
        cases j : r.protectedPart with
        | none => rfl
        | some z => have := (t z).mp j; rw [u] at this; contradiction
    rw [evaluate,g]
    cases r
    simp only [Option.map,decideAt,eq,eqP,eqN,eqD,eqT]

theorem forPart (v w c i z) :
    (evaluate v w c i).bind Result.protectedPart = some z ↔
    ∃ x, Sound i.ledger x ∧ Protected v w i x z := by
  simp only [evaluate,←register_iff,←relief_iff]
  cases register i.ledger <;> simp [decideAt,Option.map,Option.bind]

theorem owing {v w c i r} (out : evaluate v w c i = some r) :
    total i.ledger.entries + r.account.left = r.account.original.units ∧
    Origin i.ledger.file.part i.ledger.file.deal i.ledger.file.cut r.account.original := by
  obtain ⟨⟨x,h,b,_,g,_⟩,_⟩ := (evaluate_iff ..).mp out
  exact ⟨g,b.symm ▸ h.1.1⟩

theorem no_title (v w c i) (absent : atIssue i.ledger.file.part i.ledger.file.deal
    i.ledger.file.cut = none) : evaluate v w c i = none := by
  simp [evaluate,register,collect,absent]


theorem limits {v w i x z} (h : Protected v w i x z) :
    z.fits x.base.units = true ∧ z.lo = total i.ledger.entries ∧
    ∃ o, i.offer = some o ∧ z.hi - z.lo = o.act.what.units := by
  obtain ⟨o,k,g,_,_,rfl⟩ := h
  have m := Portion.bounds _ ((Portion.clear_iff ..).mpr g.1)
  rw [range_eq g] at m
  exact ⟨m.1,rfl,o,k,m.2⟩

theorem protected_iff (v w c i n) :
    ((evaluate v w c i).bind Result.protectedPart).any (fun z => z.covers n) = true ↔
    ∃ x o, Sound i.ledger x ∧ i.offer = some o ∧ Standing i.ledger x o ∧ o.ready = true ∧
      (OwnRefusal i.ledger x o ∨ w = .carry ∧ Carried v i x o) ∧
      total i.ledger.entries ≤ n ∧ n < total i.ledger.entries + o.act.what.units := by
  have mem (z : Option Delay.Part) :
      z.any (fun p => p.covers n) = true ↔ ∃ p, z = some p ∧ p.covers n = true := by
    cases z <;> simp [Option.any]
  rw [mem]
  simp only [forPart,Protected,Delay.Part.covers,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨x,h,o,t,g,r,d,rfl⟩,lo,hi⟩; exact ⟨x,o,h,t,g,r,d,lo,hi⟩
  · rintro ⟨x,o,h,t,g,r,d,lo,hi⟩; exact ⟨_,⟨x,h,o,t,g,r,d,rfl⟩,lo,hi⟩

theorem difference (v i x z) :
    (relief v .carry i x = some z ∧ relief v .own i x = none) ↔
      ∃ o, i.offer = some o ∧ Standing i.ledger x o ∧ o.ready = true ∧
        ¬ OwnRefusal i.ledger x o ∧ Carried v i x o ∧
        z = ⟨total i.ledger.entries,total i.ledger.entries + o.act.what.units⟩ := by
  constructor
  · rintro ⟨g,k⟩
    obtain ⟨o,t,q,r,n,m⟩ := (relief_iff ..).mp g
    have neg : ¬ OwnRefusal i.ledger x o := by
      intro y
      have := (relief_iff v .own i x z).mpr ⟨o,t,q,r,.inl y,m⟩
      rw [k] at this; contradiction
    exact ⟨o,t,q,r,neg,(n.resolve_left neg).2,m⟩
  · rintro ⟨o,t,q,r,n,m,g⟩
    refine ⟨(relief_iff ..).mpr ⟨o,t,q,r,.inr ⟨rfl,m⟩,g⟩,?_⟩
    simp [relief,t,own_iff,n,show (Scope.own == Scope.carry) = false from rfl]

theorem own_hold {a x o} (live : Standing a x o) (ready : o.ready = true)
    (p : Protest) (st : o.protest = some p) (doc : Identifies a.file x.base o.act.time o.papers p)
    (sep : ∀ k, p.original = some k → k ∉ numbers a x) :
    let q := request a o p
    OwnRefusal a x o ↔ Portion.hold (tender a x o) q.ask q.paper q.available q.denial q.reply
      a.file.mode = some o.act.what.units := by
  dsimp only
  rw [Portion.delay_iff]
  constructor
  · rintro ⟨d,k,_,_,h⟩
    cases Option.some.inj (k.symm.trans st)
    exact ⟨live.1,live.2.1,live.2.2.1,live.2.2.2.1,h,ready,rfl,rfl⟩
  · rintro ⟨_,_,_,_,h,_⟩; exact ⟨p,st,doc,sep,h⟩

theorem finished {i : Input} {o u} (t : i.offer = some o) (stop : o.ended = some u)
    (arrived : u.through i.ledger.file.cut = true) (v w x) : relief v w i x = none := by
  have e : i.ledger.file.cut.earlier u = false := by
    rw [←Bool.not_eq_true,Moment.before_iff]
    rw [Moment.through_iff] at arrived
    omega
  simp [relief,t,standing,beforeEnd,stop,Option.all,e]

theorem corrected_old {v a x p} (act : p.denial.act = .issue)
    (done : ∀ e ∈ a.entries, e.paid.uid = p.denial.address.event → Certified a x.base e)
    (h : Sound a x) : continuing v a x p = false := by
  rw [←Bool.not_eq_true,continuing_iff]
  rintro ⟨_,e,r,m,_,d,_,k⟩
  have g := (covered_iff ..).mpr (done e (row h.1.2.1 m).1 d.2.1.symm)
  simp [pending,act,Need.forAct,g] at k

theorem corrected_new {a x o p r} (st : o.protest = some p) (answer : o.reply = some r)
    (done : curedBy (Portion.checked (tender a x o) (request a o p)).scene r p.denial.act = true) :
    ownRefusal a x o = false := by
  rw [←Bool.not_eq_true,own_iff]
  rintro ⟨d,k,_,_,_,_,_,_,w,q,_,_,g⟩
  cases Option.some.inj (k.symm.trans st)
  change some p.denial = some w at q
  cases q
  have bad := g r answer
  rw [done] at bad; contradiction




def point (i : Input) (x : Book) (z : Delay.Part) : Delay.Span :=
  ⟨x.base,z,i.ledger.file.cut,Portion.Period.next i.ledger.file.cut,false,true⟩

theorem protection {v w i x z} (h : Protected v w i x z)
    (c : Delay.Calendar) (debt : c.debt = x.base) (applyHere : point i x z ∈ c.barriers)
    (n : Nat) (inside : z.covers n = true) :
    Delay.lateDebt c n i.ledger.file.cut = false ∧
    (Delay.openAt c n i.ledger.file.cut = true → Delay.creditor c n i.ledger.file.cut = true) ∧
    ∀ ground, ForcedUse.sanction c n i.ledger.file.cut ground = false := by
  have step : i.ledger.file.cut.earlier (Portion.Period.next i.ledger.file.cut) = true := by
    simp [Moment.before_iff,Portion.Period.next]
  have hit : Delay.affects c.debt n (point i x z) = true :=
    by simp [Delay.affects,point,debt,(limits h).1,inside,step]
  have now : Delay.ongoing (point i x z) i.ledger.file.cut = true :=
    by simp [Delay.ongoing,point,step,show i.ledger.file.cut.through i.ledger.file.cut = true
      from by simp [Moment.through]]
  have pause : Delay.paused c n i.ledger.file.cut = true :=
    (List.any_eq_true ..).mpr ⟨_,applyHere,by simp [hit,now]; rfl⟩
  have no : Delay.lateDebt c n i.ledger.file.cut = false := by simp [Delay.lateDebt,Delay.late,pause]
  exact ⟨no,fun openNow => (Bool.and_eq_true ..).mpr ⟨openNow,
    (List.any_eq_true ..).mpr ⟨_,applyHere,by simp [hit,now]⟩⟩,fun g => by simp [ForcedUse.sanction,no]⟩


theorem offer_after {xs : List (Item Delivery)} {o : Item Delivery}
    (h : Trace.Admissible (xs ++ [o])) :
    ∀ p ∈ xs, p.uid ≠ o.uid ∧ p.time.earlier o.time = true := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    cases h with
    | cons _ _ tail sep =>
      intro q m
      rcases List.mem_cons.mp m with rfl|g
      · have z := sep o (List.mem_append_of_mem_right _ (.head _))
        exact ⟨z.1,(Moment.before_iff ..).mpr z.2⟩
      · exact ih tail q g



theorem accepted {i : Input} {o e} (t : i.offer = some o) (m : e ∈ i.ledger.entries)
    (paid : e.paid.uid = o.act.uid ∨ o.act.time.through e.paid.time = true)
    (v w x) : relief v w i x = none := by
  have no : ¬Standing i.ledger x o := by
    intro h
    have seq : Trace.Admissible (i.ledger.entries.map Entry.paid ++ [o.act]) := h.1.1
    have k := offer_after seq e.paid (List.mem_map.mpr ⟨e,m,rfl⟩)
    have z := paid.resolve_left k.1
    rw [Moment.through_iff] at z
    rw [Moment.before_iff] at k
    omega
  simp [relief,t,standing_iff,no]

theorem no_refusal {i : Input} (prior : i.prior = none)
    (absent : ∀ o, i.offer = some o → o.protest = none) (v w x) :
    relief v w i x = none := by
  cases k : i.offer with
  | none => simp [relief,k]
  | some o => simp [relief,k,ownRefusal,absent o k,carry,prior,Option.any]

theorem separate {v i x o} (p : Carried v i x o) (q : OwnRefusal i.ledger x o) :
    ∃ u d, i.prior = some u ∧ o.protest = some d ∧
      u.denial.address.whenAt.earlier d.denial.address.whenAt = true := by
  obtain ⟨u,m,_,early⟩ := p
  obtain ⟨d,t,_,_,_,_,_,_,z,b,k,_⟩ := q
  change some d.denial = some z at b
  cases b
  have time : o.act.time.through d.denial.address.whenAt = true := k.2.2.2.2.1
  refine ⟨u,d,m,t,?_⟩
  rw [Moment.before_iff] at early ⊢
  rw [Moment.through_iff] at time
  omega


theorem project (v w c i) :
    (evaluate v w c i).map Result.account = readAt v i.ledger := by
  unfold evaluate readAt
  cases register i.ledger <;> rfl

theorem common_input (f es p o w c) (h : Early f es) :
    (evaluate .atReceipt w c ⟨⟨f,es,[]⟩,p,o⟩).map Result.account = Active.readAt f es :=
  (project ..).trans (common f es h)

theorem old_domain (f es p o w c s) :
    Active.readAt f es = some s ↔
    Early f es ∧ ∃ r, evaluate .atReceipt w c ⟨⟨f,es,[]⟩,p,o⟩ = some r ∧ r.account = s := by
  constructor
  · intro out
    obtain ⟨_,_,_,g,_⟩ := (Active.answer_iff ..).mp out
    have h := ((course_iff ..).mp g).2
    have a := (common_input f es p o w c h).trans out
    refine ⟨h,?_⟩
    cases m : evaluate .atReceipt w c ⟨⟨f,es,[]⟩,p,o⟩ with
    | none => rw [m] at a; contradiction
    | some r => rw [m] at a; exact ⟨r,rfl,Option.some.inj a⟩
  · rintro ⟨h,r,k,rfl⟩
    rw [←common_input f es p o w c h,k]; rfl

end Dogma.Bilateral.History.Papers.LaterReceipts
