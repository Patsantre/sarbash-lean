import Dogma.SaleText
import Dogma.SaleRequest




set_option autoImplicit false
namespace Dogma.Sale.Titles
open Signed

structure Ticket where
  act : Item Delivery
  package : Option Key
  forced : Bool
  deriving DecidableEq, Repr

structure File where
  xs : List Draft
  s : Terms
  signs : Origin.Assembly
  bag : Key
  startOwner : Person
  cashOwner : Person
  log : List Ticket
  cut : Moment
  deriving DecidableEq, Repr

def seen (f : File) := f.log.filter fun x => x.act.time.through f.cut
def deal (f : File) : DealFile :=
  ⟨f.s,f.signs,(seen f).map Ticket.act,f.cut⟩

def matchesTicket (f : File) (x : Ticket) :=
  match x.package with
  | none => (transfer f.s).direct x.act && x.act.what.units == 1
  | some k => k == f.bag && (fee f.s).direct x.act && x.act.what.units == f.s.price

def Marked (f : File) (x : Ticket) :=
  (x.package = none ∧ Qualifies (transfer f.s) x.act ∧ x.act.what.units = 1) ∨
  (x.package = some f.bag ∧ Qualifies (fee f.s) x.act ∧ x.act.what.units = f.s.price)

theorem ticket_iff (f x) : matchesTicket f x = true ↔ Marked f x := by
  cases h : x.package <;> simp [matchesTicket,Marked,h,direct_iff,and_assoc]

def credible (f : File) (r : Report) :=
  f.startOwner == f.s.seller && f.cashOwner == f.s.buyer &&
  (seen f).all (matchesTicket f) &&
  r.article.extra == 0 && r.payment.extra == 0

def Credible (f : File) (r : Report) :=
  f.startOwner = f.s.seller ∧ f.cashOwner = f.s.buyer ∧
  (∀ e ∈ seen f, Marked f e) ∧ r.article.extra = 0 ∧ r.payment.extra = 0

theorem credible_iff (f r) : credible f r = true ↔ Credible f r := by
  simp [credible,Credible,List.all_eq_true,ticket_iff,and_assoc]

def inspect (f : File) : Option Report := do
  let r ← Signed.read f.xs (deal f)
  if credible f r then some r else none

def History (f : File) (r : Report) :=
  selecting f.signs f.xs = [⟨f.signs.draft,f.s⟩] ∧ Result (deal f) r ∧ Credible f r

theorem inspect_iff (f r) : inspect f = some r ↔ History f r := by
  have h : History f r ↔ Signed.read f.xs (deal f) = some r ∧ Credible f r := by
    rw [read_iff,History,and_assoc]
    rfl
  rw [h,←credible_iff]
  cases g : Signed.read f.xs (deal f) with
  | none => simp [inspect,g]
  | some v =>
    by_cases e : credible f v = true <;> simp [inspect,g,e]
    · intro w; rw [←w]; exact e
    intro w; rw [←w]; exact Bool.eq_false_iff.mpr e

inductive Reading where | successive | endpoints
  deriving DecidableEq, Repr

structure Owners where
  thing : Key
  holder : Person
  bag : Key
  payee : Person
  deriving DecidableEq, Repr


def titles (f : File) (r : Report) (w : Reading) : Option Owners :=
  if w == .endpoints && ((r.article.openAmount == 0) != (r.payment.openAmount == 0))
  then none else
    some ⟨f.s.thing,r.owner,f.bag,if r.payment.openAmount == 0 then f.s.seller else f.cashOwner⟩

def claim (b : Bond) (a : Account) :=
  if a.openAmount == 0 then none else
    some (Outstanding.Request.mk b.deal b.key {b.answer with quantity:=a.openAmount})

structure View where
  owners : Option Owners
  goods : Option Outstanding.Request
  money : Option Outstanding.Request
  records : List Ticket
  deriving Repr, DecidableEq

def answer (f : File) (w : Reading) :=
  (inspect f).map fun r =>
    View.mk (titles f r w) (claim (transfer f.s) r.article) (claim (fee f.s) r.payment) (seen f)

theorem answer_iff (f w v) : answer f w = some v ↔
    ∃ r, History f r ∧ v.owners = titles f r w ∧
      v.goods = claim (transfer f.s) r.article ∧ v.money = claim (fee f.s) r.payment ∧
      v.records = seen f := by
  cases v
  cases h : inspect f <;> simp [answer,h,←inspect_iff,eq_comm,and_assoc]

theorem passed (f r) (h : History f r) (w : Reading)
    (x : r.article.openAmount=0) (y : r.payment.openAmount=0) :
    answer f w = some ⟨some ⟨f.s.thing,f.s.buyer,f.bag,f.s.seller⟩,none,none,seen f⟩ ∧
    r.sellerAcquires = f.s.price := by
  obtain ⟨_,_,_,_,_,_,p,own,_,n⟩ := h.2.1
  have oo : r.owner=f.s.buyer := own x
  have m : r.payment.credited=f.s.price := by
    have q : r.payment.credited+r.payment.openAmount=f.s.price := p.1
    simpa [y] using q
  exact ⟨by simp [answer,(inspect_iff ..).mpr h,titles,claim,x,y,oo],n.trans m⟩

theorem inStages (f r) (h : History f r) :
    titles f r .successive = some
     ⟨f.s.thing,if r.article.openAmount=0 then f.s.buyer else f.s.seller,
      f.bag,if r.payment.openAmount=0 then f.s.seller else f.s.buyer⟩ := by
  obtain ⟨_,_,_,_,_,_,_,w,u,_⟩ := h.2.1
  have q := h.2.2.2.1
  by_cases g : r.article.openAmount=0
  · have x : r.owner=f.s.buyer := w g
    simp [titles,x,g,q]
  · have x : r.owner=f.s.seller := u g
    simp [titles,x,g,q]

theorem current (b : Bond) (a : Account) (es : List (Item Delivery)) (t : Moment) (r : Outstanding.Request) (hd : b.debtor ≠ b.creditor)
    (ha : b.conduct = .doAct) (hu : 0 < b.units) (ho : Trace.Admissible es)
    (h : balance b t es = a) :
    claim b a = some r ↔ Outstanding.check b t es r = some true := by
  cases r with
  | mk d k body =>
    cases body
    simp [Outstanding.check,Outstanding.allowed,hd,ha,hu,Trace.ordered_iff,ho,h,
      claim,Bond.matches,Bond.answer,and_assoc]
    split <;> simp_all <;> omega

theorem duties (f r v w) (h : History f r) (k : answer f w = some v) (q) :
    (v.goods=some q ↔ Outstanding.check (transfer f.s) f.cut (deal f).events q = some true) ∧
    (v.money=some q ↔ Outstanding.check (fee f.s) f.cut (deal f).events q = some true) := by
  obtain ⟨_,no,_,price,_,_⟩ := Signed.formed ((read_iff f.xs (deal f) r).mpr ⟨h.1,h.2.1⟩)
  obtain ⟨scope,x,y,g,p,ba,bp,_⟩ := h.2.1
  have tr := scope.2.2.2.2.2.2.1
  have ga : balance (transfer f.s) f.cut (deal f).events = r.article :=
    (balance_iff ..).mpr ⟨x,g,ba⟩
  have pa : balance (fee f.s) f.cut (deal f).events = r.payment :=
    (balance_iff ..).mpr ⟨y,p,bp⟩
  simp only [answer,(inspect_iff ..).mpr h,Option.map,Option.some.injEq] at k
  subst v
  exact ⟨current _ _ _ _ _ no rfl (Nat.zero_lt_succ _) tr ga,
    current _ _ _ _ _ (Ne.symm no) rfl price tr pa⟩

theorem acquired_iff (f r) (h : History f r) (w : Reading) :
    titles f r w = some ⟨f.s.thing,f.s.buyer,f.bag,f.s.seller⟩ ↔
    r.article.openAmount=0 ∧ r.payment.openAmount=0 := by
  have d : f.s.seller ≠ f.s.buyer :=
    (Signed.formed ((read_iff f.xs (deal f) r).mpr ⟨h.1,h.2.1⟩)).2.1
  obtain ⟨_,_,_,_,_,_,_,yes,no,_⟩ := h.2.1
  have cs := h.2.2.2.1
  by_cases a : r.article.openAmount=0
  · have e : r.owner=f.s.buyer := yes a
    cases w <;> by_cases p : r.payment.openAmount=0 <;> simp [titles,a,e,cs,p,Ne.symm d]
  · have e : r.owner=f.s.seller := no a
    cases w <;> by_cases p : r.payment.openAmount=0 <;> simp [titles,a,e,cs,p,d]

theorem asDocumented (f w v) (ok : answer f w = some v) (k : Ticket) :
    k ∈ v.records ↔ k ∈ f.log ∧ k.act.time.through f.cut = true := by
  obtain ⟨_,_,_,_,_,t⟩ := (answer_iff ..).mp ok
  rw [t,seen,List.mem_filter]

end Dogma.Sale.Titles
