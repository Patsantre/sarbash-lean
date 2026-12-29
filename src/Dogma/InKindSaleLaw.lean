import Dogma.InKindSaleCover
import Dogma.Quotation

set_option autoImplicit false
namespace Dogma.Cession.InKindSale
open Personal.Promise (Suit recover)
open Personal.Promise.Natural (damage unpriced)



inductive Measure where
  | unknown
  | zero
  | assessed (loss : Redress.Loss) (basis : Bool)
  deriving Repr, DecidableEq

inductive Answer where
  | noPromise
  | checkPaper
  | notTriggered
  | excluded
  | unmeasured
  | noLoss
  | checkLoss
  | cash (claim : Suit)
  deriving Repr, DecidableEq

def amount (f : File) (p : Paper) : Measure → Answer
  | .unknown => .unmeasured
  | .zero => .noLoss
  | .assessed l basis =>
    if proven f p l basis then
      match recover (cover f p) (damage (principal f) p.text.currency l.units) f.cut with
      | some z => .cash z
      | none => .checkLoss
    else .checkLoss

def answer (f : File) (paper : Option Paper) (v : Measure) : Answer :=
  match paper with
  | none => .noPromise
  | some p =>
    if linked f p then
      if failed f then
        if unpriced (cover f p) (principal f) f.cut p.text.currency = .unknown
        then amount f p v else .excluded
      else .notTriggered
    else .checkPaper

def Open (f : File) (p : Paper) :=
  Linked f p ∧ Breach f ∧ p.includesLoss = true ∧ 0 < p.text.cap

def Valued (f : File) (p : Paper) (v : Measure) (r : Answer) :=
  (v = .unknown ∧ r = .unmeasured) ∨ (v = .zero ∧ r = .noLoss) ∨
  ∃ l b, v = .assessed l b ∧
    ((¬ Proven f p l b ∧ r = .checkLoss) ∨ (Proven f p l b ∧ r = .cash (suit f p l.units)))

def Outcome (f : File) (paper : Option Paper) (v : Measure) (r : Answer) :=
  (paper = none ∧ r = .noPromise) ∨ ∃ p, paper = some p ∧
   ((¬ Linked f p ∧ r = .checkPaper) ∨
    (Linked f p ∧ ¬ Breach f ∧ r = .notTriggered) ∨
    (Linked f p ∧ Breach f ∧ (p.includesLoss = false ∨ p.text.cap = 0) ∧ r = .excluded) ∨
    (Open f p ∧ Valued f p v r))

theorem amount_iff (f p v r) (h : Admissible f) (a : Open f p) :
    amount f p v = r ↔ Valued f p v r := by
  cases v with
  | unknown | zero => simp [amount,Valued] <;> exact eq_comm
  | assessed l b =>
    by_cases w : Proven f p l b
    · have pos := w.2.2.2.2.2.2.2.2.2.1
      have u := (recover_iff _ _ l.units _ h a.1).mpr
        ⟨a.2.1,a.2.2.1,pos,a.2.2.2,rfl⟩
      simp [amount,proven_iff,w,u,Valued,and_assoc] <;> exact eq_comm
    · simp [amount,proven_iff,w,Valued,and_assoc] <;> exact eq_comm

theorem answer_iff (f paper v r) (h : Admissible f) :
    answer f paper v = r ↔ Outcome f paper v r := by
  cases paper with
  | none => simp [answer,Outcome] <;> exact eq_comm
  | some p =>
    by_cases j : Linked f p
    · by_cases b : Breach f
      · by_cases a : p.includesLoss = true ∧ 0 < p.text.cap
        · have m := (monetary_iff _ _ h j).mpr ⟨b,a⟩
          simpa [answer,linked_iff,j,failed_iff,b,m,Outcome,Open,a.1,a.2,Nat.ne_of_gt a.2]
            using (amount_iff f p v r h ⟨j,b,a⟩)
        · have m := mt (monetary_iff _ _ h j).mp (fun z => a z.2)
          have out : p.includesLoss = false ∨ p.text.cap = 0 := by
            cases e : p.includesLoss <;> simp [e] at a ⊢ <;> omega
          simp [answer,linked_iff,j,failed_iff,b,m,Outcome,Open,a,out] <;> exact eq_comm
      · simp [answer,linked_iff,j,failed_iff,b,Outcome,Open] <;> exact eq_comm
    · simp [answer,linked_iff,j,Outcome,Open] <;> exact eq_comm

theorem cash_iff (f paper v r) (h : Admissible f) :
    answer f paper v = .cash r ↔
    ∃ p l b, paper = some p ∧ v = .assessed l b ∧ Open f p ∧
      Proven f p l b ∧ r = suit f p l.units := by
  rw [answer_iff _ _ _ _ h]
  simp [Outcome,Valued]
  constructor
  · rintro ⟨p,u,k,l,b,g,x,y⟩
    exact ⟨p,u,l,b,g,k,x,y⟩
  · rintro ⟨p,u,l,b,g,k,x,y⟩
    exact ⟨p,u,k,l,b,g,x,y⟩

theorem unknown_iff (f paper v) (h : Admissible f) :
    answer f paper v = .unmeasured ↔
    ∃ p, paper = some p ∧ Open f p ∧ v = .unknown := by
  rw [answer_iff _ _ _ _ h]
  simp [Outcome,Valued]


theorem cedent_iff (f paper v r) (h : Admissible f) :
    (answer f paper v = .cash r ∧ r.p = f.sale.m.old) ↔
    ∃ p l b, paper = some p ∧ v = .assessed l b ∧ Open f p ∧
      Warranty.bound f.sale.m p.text = true ∧ Proven f p l b ∧ r = suit f p l.units := by
  rw [cash_iff _ _ _ _ h]
  constructor
  · rintro ⟨⟨p,l,b,u,g,k,x,rfl⟩,w⟩
    exact ⟨p,l,b,u,g,k,(former_iff _ _ k.1).mpr w,x,rfl⟩
  · rintro ⟨p,l,b,u,g,k,w,x,rfl⟩
    exact ⟨⟨p,l,b,u,g,k,x,rfl⟩,(former_iff _ _ k.1).mp w⟩

theorem onlyMoney (f paper v r) (h : Admissible f) (c : answer f paper v = .cash r) :
    ∃ p l b, paper = some p ∧ v = .assessed l b ∧
      r.k = f.sale.m.next ∧ r.p = p.signer ∧ r.asset = .money l.currency ∧
      r.qty = min l.units p.text.cap ∧ 0 < r.qty ∧
      Redress.consequence (incident f) f.cut l b = some (Redress.newDuty (incident f) l) := by
  obtain ⟨p,l,b,x,y,k,w,rfl⟩ := (cash_iff _ _ _ _ h).mp c
  have pos := w.2.2.2.2.2.2.2.2.2.1
  have cap := k.2.2.2
  refine ⟨p,l,b,x,y,rfl,rfl,by rw [w.1]; rfl,rfl,?_,?_⟩
  · change 0 < min l.units p.text.cap
    omega
  · have a := ((Bool.and_eq_true ..).mp ((proven_iff ..).mpr w)).2
    obtain ⟨z,g⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨i,ok,ne,_⟩ := (Redress.cause ..).mp g
    exact (Redress.cause ..).mpr ⟨i,ok,ne,rfl⟩

structure Report where
  transfer : Share
  received : Nat
  missing : Nat
  toSend : Nat
  defect : Bool
  refusal : Refusal
  proper : Bool
  breach : Bool
  price : Option Nat
  surety : Answer
  deriving Repr, DecidableEq



def evaluate (f : File) (p : Option Paper) (v : Measure) : Option Report :=
  if admitted f then some ⟨share f,count f.goods,gap f,forward f,f.defect,f.refusal,
    proper f,failed f,matured f,answer f p v⟩ else none

def Result (f : File) (p : Option Paper) (v : Measure) (z : Report) :=
  Admissible f ∧
  change f.sale.right (Exchange.proposal f.sale) f.cut true = some z.transfer ∧
  z.received = count f.goods ∧ count f.goods + z.missing = (debt f).units ∧
  ((f.retain = true ∧ z.toSend = 0) ∨ (f.retain = false ∧ f.sent + z.toSend = atOld f)) ∧
  z.defect = f.defect ∧ z.refusal = f.refusal ∧
  (z.proper = true ↔ count f.goods = (debt f).units ∧ f.defect = false) ∧
  (z.breach = true ↔ Breach f) ∧ z.price = matured f ∧ Outcome f p v z.surety

theorem evaluate_iff (f p v z) : evaluate f p v = some z ↔ Result f p v z := by
  by_cases h : Admissible f
  · simp only [evaluate,admitted_iff,h,if_true,Option.some.injEq,Result,(bearer _ h).1,
      ← shortage_iff f _ h.2.2,← forward_iff f _ h.2.2,← proper_iff,← failed_iff,
      ← answer_iff f p v _ h,true_and]
    constructor
    · rintro rfl
      simp
    · rintro ⟨u,w,k,x,l,g,a,b,y,m⟩
      have e := Bool.eq_iff_iff.mpr a
      have d := Bool.eq_iff_iff.mpr b
      cases z
      simp only at *
      rw [← u,w,← k,← x,l,g,e,d,y,← m]
  · simp [evaluate,admitted_iff,h,Result]

theorem noPromise (f v z) (ok : evaluate f none v = some z) :
    z.surety = .noPromise ∧ z.transfer.acquired.b.creditor = f.sale.m.next ∧
      z.transfer.acquired.b.debtor = f.sale.m.debtor ∧
      z.transfer.acquired.b.object = .thing f.article ∧
      z.transfer.acquired.b.units = f.sale.right.b.units ∧
      z.transfer.acquired.terms = f.sale.right.terms ∧
      (z.toSend > 0 ↔ f.retain = false ∧ f.sent < atOld f) := by
  obtain ⟨h,j,_⟩ := (evaluate_iff ..).mp ok
  have e := (bearer _ h).1
  rw [e] at j
  rw [evaluate,if_pos ((admitted_iff ..).mpr h)] at ok
  cases ok
  refine ⟨rfl,rfl,(bearer _ h).2.2.2.1,h.2.2.2.1,rfl,rfl,?_⟩
  have q := (forward_iff f (forward f) h.2.2).mp rfl
  simp only
  rcases q with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a] <;> omega



theorem possible_iff (f : File) (l : Redress.Loss) (basis : Evidence) :
    (Redress.assess (incident f) f.cut l basis).allows true = true ↔
    basis.allows true = true ∧ Breach f ∧ l.atTime.inside (breachTime f) f.cut = true ∧
    l.deal = (debt f).deal ∧ l.obligation = (debt f).key ∧ l.victim = (debt f).creditor ∧
    l.responsibleFor = (debt f).debtor ∧ l.linked = true ∧ 0 < l.units ∧ l.id ≠ (debt f).key := by
  rw [Redress.possible,Redress.Interest,incident_iff]
  simp only [and_assoc]
  rfl




structure Rate where
  obligation : Bond
  currency : Key
  perUnit : Scale
  applies : Bool
  deriving Repr, DecidableEq

def quoteGap (f : File) (r : Rate) : Option Nat :=
  if r.applies && r.obligation == debt f && !f.defect && failed f &&
      decide (0 < r.perUnit.numerator) then r.perUnit.exact (gap f) else none

theorem quote_iff (f r n) :
    quoteGap f r = some n ↔
    r.applies = true ∧ r.obligation = debt f ∧ f.defect = false ∧ Breach f ∧
    0 < r.perUnit.numerator ∧ 0 < r.perUnit.denominator ∧
    n * r.perUnit.denominator = gap f * r.perUnit.numerator := by
  unfold quoteGap
  split
  · next a =>
    simp [and_assoc,failed_iff] at a
    obtain ⟨i,j,k,m,p⟩ := a
    simp [Scale.exact_iff,i,j,k,m,p]
  · next a =>
    simp [and_assoc,failed_iff] at a
    simp
    intro i j k m v
    exact False.elim (Nat.ne_of_gt v (a i j k m))



def priced (f : File) (r : Rate) (l : Redress.Loss) (b : Bool) : Option Measure :=
  if r.currency == l.currency && quoteGap f r == some l.units
  then some (.assessed l b) else none

theorem priced_iff (f r l b v) :
    priced f r l b = some v ↔ r.currency = l.currency ∧ quoteGap f r = some l.units ∧
      v = .assessed l b := by
  simp [priced,and_assoc]
  intros
  exact eq_comm


theorem independent (f p v c) :
    answer {f with conditional := c} p v = answer f p v ∧
    forward {f with conditional := c} = forward f ∧
    admitted {f with conditional := c} = admitted f ∧
    fault {f with conditional := c} = fault f := ⟨rfl,rfl,rfl,rfl⟩

theorem oldPrice (f) (h : f.conditional = false ∨ proper f = true) :
    matured f = (Exchange.bill f.sale f.cut f.prices).map Exchange.Price.matured := by
  rcases h with a | a <;> simp [matured,a]


theorem afterSale_none (r : Right) (a c d ok p xs t bad k) (h : r.b.object = .thing k) :
    Warranty.afterSale r a c d ok p xs t bad = none := by
  cases e : Warranty.afterSale r a c d ok p xs t bad with
  | none => rfl
  | some z =>
    obtain ⟨s,n⟩ := z
    obtain ⟨⟨_,_,_,_,_,_,_,_,sp⟩,cl,_⟩ := (Warranty.sale_iff ..).mp e
    have m := ((Warranty.clean_iff ..).mp cl).1
    simp [sp.2.1,onMoney,h] at m



theorem secure_iff (f p l b n) (h : Admissible f) (a : Open f p)
    (s : p.signer = f.sale.m.old) (w : Proven f p l b) :
    (∃ r, answer f (some p) (.assessed l b) = .cash r ∧ r.qty = n) ↔
    Warranty.secure f.sale.m (some p.text) l.units 0 (due f).day f.cut.day false = some n := by
  have z := (cash_iff f (some p) (.assessed l b) (suit f p l.units) h).mpr
    ⟨p,l,b,rfl,rfl,a,w,rfl⟩
  have g := (former_iff _ _ a.1).mpr s
  have u := (time _ h a.2.1).2.2.2
  simp [z,suit,Warranty.secure,g,Nat.not_lt.mpr u,a.2.1.1,Nat.min_comm]



theorem oldForward (f : File) (h : Admissible f) (x bx y out)
    (ok : Forward.audit f.sale.right f.sale.m (.agreement f.sale.consent) true bx x y .yes =
      some out)
    (all : f.retain = false) (one : f.goods = [x]) (sent : f.sent = Forward.wired y) :
    out.stillToSend = some (forward f) := by
  have total := (Forward.totals _ _ _ _ _ _ _ _ _ ok).2.2.2.2.1
  have receipt := ((Forward.exact ..).mp ok).1
  have q := ((Mail.Fiction.record ..).mp receipt).2.2.2.1
  have form := (Exchange.formed_iff ..).mp ((Bool.and_eq_true ..).mp h.1).1
  have recipient : x.what.recipient = f.sale.m.old :=
    q.2.2.1.2.1.symm.trans form.2.1.2.2.2.1
  have z := (forward_iff f (forward f) h.2.2).mp rfl
  simp [all,atOld,one,recipient,count,sent] at z
  rw [Forward.remainder _ _ _ _ _ _ _ _ _ _ ok]
  by_cases k : out.initial.unapplied = 0 <;> simp [k] <;> omega



theorem directCount (b : Bond) (t : Moment) (xs : Exchange.Entries)
    (ok : ∀ x ∈ xs, Qualifies b x ∧ x.time.through t = true) :
    volume b t xs = count xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨q,m⟩ := ok x (List.mem_cons_self ..)
    rw [volume,if_pos ⟨m,(direct_iff ..).mpr q⟩,count,ih]
    exact fun y hy => ok y (List.mem_cons_of_mem _ hy)




theorem natural (f p l b) (h : Admissible f) (a : Open f p)
    (w : Proven f p l b) (good : f.defect = false)
    (direct : ∀ x ∈ f.goods, x.what.recipient = f.sale.m.next) :
    ∃ z, Personal.Promise.Natural.read (cover f p) (principal f) f.cut f.goods
          ⟨.no,.no⟩ p.text.currency (some l.units) = some z ∧
      z.account.openAmount = gap f ∧ 0 < z.account.openAmount ∧ z.special = none ∧
      ∀ r, z.usual = .known (some r) ↔ answer f (some p) (.assessed l b) = .cash r := by
  have form := (Exchange.formed_iff ..).mp ((Bool.and_eq_true ..).mp h.1).1
  obtain ⟨act,obj,_,order,_,events,_⟩ := h.2.2
  have old := form.2.1.2.2.2.1
  have sep := form.2.1.2.2.2.2.1
  have next := form.2.1.2.2.2.2.2.1
  have hd := (bearer _ h).2.2.2.1
  have facts (x) (mem : x ∈ f.goods) :
      Qualifies (debt f) x ∧ f.sale.m.date.through x.time = true ∧ x.time.through f.cut = true := by
    obtain ⟨u,t,_,q⟩ := events x mem
    refine ⟨?_,by simp [Moment.through,u],t⟩
    rcases q with q | q
    · exact q
    · have neq : x.what.recipient ≠ f.sale.right.b.creditor := by
        rw [direct x mem,old]
        exact Ne.symm sep
      have no := wrong_recipient _ _ neq
      rw [(direct_iff ..).mpr q] at no
      contradiction
  have q : Personal.Promise.Natural.History (principal f) f.cut f.goods :=
    ⟨act,by change (debt f).debtor ≠ f.sale.m.next; rw [hd]; exact next,
     form.2.2.1,form.1,order,facts⟩
  have vol := directCount (debt f) f.cut f.goods fun x i => ⟨(facts x i).1,(facts x i).2.2⟩
  have yes := (Personal.Promise.Natural.history_iff ..).mpr q
  unfold Personal.Promise.Natural.read
  rw [if_pos yes]
  refine ⟨_,rfl,?_,?_,?_,?_⟩
  · exact congrArg (fun n => (debt f).units - n) vol
  · have less := a.2.1.2.2.resolve_right (by simp [good])
    change 0 < (debt f).units - volume (debt f) f.cut f.goods
    rw [vol]
    omega
  · rfl
  · intro r
    have claim := (cash_iff _ _ _ (suit f p l.units) h).mpr ⟨p,l,b,rfl,rfl,a,w,rfl⟩
    have fromOld := (recover_iff f p l.units (suit f p l.units) h a.1).mpr
      ⟨a.2.1,a.2.2.1,w.2.2.2.2.2.2.2.2.2.1,a.2.2.2,rfl⟩
    have thing : (principal f).debt.object = .thing f.article := obj
    simp only [Personal.Promise.Natural.ordinary,thing,claim]
    unfold damage at fromOld
    simp [fromOld]




theorem addPaper_iff (f p v r) :
    (∃ z, evaluate f none v = some z ∧ z.surety = .noPromise ∧
      evaluate f (some p) v = some {z with surety := .cash r} ∧ r.p = f.sale.m.old) ↔
    Admissible f ∧ Open f p ∧ p.signer = f.sale.m.old ∧
      ∃ l b, v = .assessed l b ∧ Proven f p l b ∧ r = suit f p l.units := by
  constructor
  · rintro ⟨z,a,_,c,old⟩
    have h := ((evaluate_iff ..).mp a).1
    rw [evaluate,if_pos ((admitted_iff ..).mpr h)] at c
    have eq := congrArg Report.surety (Option.some.inj c)
    obtain ⟨q,l,b,g,w,k,u,x,rfl⟩ := (cedent_iff f (some p) v r h).mp ⟨eq,old⟩
    cases g
    exact ⟨h,k,(former_iff _ _ k.1).mp u,l,b,w,x,rfl⟩
  · rintro ⟨h,a,old,l,b,g,w,rfl⟩
    have k := (cash_iff f (some p) v (suit f p l.units) h).mpr ⟨p,l,b,rfl,g,a,w,rfl⟩
    rw [evaluate,evaluate,if_pos ((admitted_iff ..).mpr h),if_pos ((admitted_iff ..).mpr h),k]
    exact ⟨_,rfl,rfl,rfl,old⟩



theorem quality_iff (f) (all : count f.goods = (debt f).units)
    (closed : (due f).day < f.cut.day) (normal : f.refusal = .absent) :
    failed f = true ↔ f.defect = true := by
  simp [failed_iff,Breach,closed,normal,all]





def atSigning (f : File) (gated : Bool) (p : Option Paper) (v : Measure) :=
  if !gated || (Exchange.bill f.sale f.sale.m.date f.prices).any (fun a => a.left == 0)
  then evaluate f p v else none

theorem atSigning_iff (f gated p v z) :
    atSigning f gated p v = some z ↔ Result f p v z ∧
    (gated = false ∨ ∃ t n, Exchange.term f.sale = some t ∧
      Received t.bond f.sale.m.date f.prices n ∧ t.bond.units ≤ n) := by
  have g : (Exchange.bill f.sale f.sale.m.date f.prices).any (fun a => a.left == 0) = true ↔
      ∃ t n, Exchange.term f.sale = some t ∧
        Received t.bond f.sale.m.date f.prices n ∧ t.bond.units ≤ n := by
    cases e : Exchange.term f.sale <;>
      simp [Exchange.bill,e,Exchange.statement,Option.any,← received_iff,Nat.sub_eq_zero_iff_le]
  have a : (!gated) = true ↔ gated = false := by simp
  simp only [atSigning,Bool.or_eq_true,a,g,← evaluate_iff]
  split
  · next h => simp only [Bool.or_eq_true,a,g] at h; simp only [h,and_true]
  · next h => simp only [Bool.or_eq_true,a,g] at h; simp only [h,and_false]

end Dogma.Cession.InKindSale
