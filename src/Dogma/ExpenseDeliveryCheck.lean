import Dogma.ExpenseDelivery


set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Extras
open Billing (Invoice Cost)
open Rights (Expense)

def sound (v : Timing) (x : File) (ps : List Proof) (w : Cost) :=
  let k := x.order
  let t := x.assessed
  let xs := Billing.present w t
  Billing.legal k t && charge v x ps w.invoice && EventKeys.distinct (Billing.ids k w) &&
  EventKeys.disjoint [w.invoice] (prior k.c t) &&
  EventKeys.disjoint xs (prior k.c t) && Trace.ordered xs &&
  (xs.all fun e => e.uid != w.invoice.uid && e.uid != k.opening.uid &&
    w.invoice.time.earlier e.time && (Billing.owed w.invoice).direct e) &&
  decide (Billing.used w t ≤ w.invoice.what.amount)

def Sound (v : Timing) (x : File) (ps : List Proof) (w : Cost) :=
  let k := x.order
  let t := x.assessed
  let xs := Billing.present w t
  Open k.rule k.c k.j k.scale k.opening t ∧ Ground v x ps w.invoice ∧
  EventKeys.Unique (Billing.ids k w) ∧
  (∀ e ∈ prior k.c t, w.invoice.uid ≠ e.uid) ∧
  (∀ p ∈ xs, ∀ e ∈ prior k.c t, p.uid ≠ e.uid) ∧
  Trace.Admissible xs ∧
  (∀ e ∈ xs, e.uid ≠ w.invoice.uid ∧ e.uid ≠ k.opening.uid ∧
    w.invoice.time.earlier e.time = true ∧ Qualifies (Billing.owed w.invoice) e) ∧
  Billing.used w t ≤ w.invoice.what.amount

theorem sound_iff (v x ps w) : sound v x ps w = true ↔ Sound v x ps w := by
  simp [sound,Sound,Billing.legal,signature,charge_iff,EventKeys.distinct_iff,
    EventKeys.disjoint_iff,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]

def acceptLine (v : Timing) (r : Reading) (x : File) (ps : List Proof) (a : Expense) :=
  let s := x.slice r (some a)
  (x.order.rule != Rule.synopsis && Rights.supports s && EventKeys.distinct (Rights.names s) &&
    (sound v x ps a.cost && EventKeys.distinct a.pieces &&
      a.pieces.length == Billing.net r.view a.cost x.assessed) &&
    s.others.all (Rights.linked s)) && Pay.steady s x.seen x.refunds

def Good (v : Timing) (r : Reading) (x : File) (ps : List Proof) (a : Expense) :=
  let s := x.slice r (some a)
  x.order.rule ≠ Rule.synopsis ∧ Rights.supports s = true ∧ EventKeys.Unique (Rights.names s) ∧
    Sound v x ps a.cost ∧ EventKeys.Unique a.pieces ∧
    a.pieces.length = Billing.net r.view a.cost x.assessed ∧
    (∀ l ∈ s.others, Interest (breach x.order.c) x.assessed l.loss ∧
      l.loss.currency = x.order.c.unit ∧ EventKeys.Unique l.pieces ∧ l.pieces.length = l.loss.units) ∧
    Pay.Stable s x.seen x.refunds

theorem line_iff (v r x ps a) : acceptLine v r x ps a = true ↔ Good v r x ps a := by
  simp only [acceptLine,Good,Bool.and_eq_true,bne_iff_ne,EventKeys.distinct_iff,
    sound_iff,beq_iff_eq,List.all_eq_true,Rights.harm,Pay.current,and_assoc]
  rfl


def approve (v : Timing) (r : Reading) (x : File) (ps : List Proof) :=
  valid x ps && x.joined && checked r x none &&
    (x.expenses r.view).all (acceptLine v r x ps)

def Proven (v : Timing) (r : Reading) (x : File) (ps : List Proof) :=
  Valid x ps ∧ x.Joined ∧ Checked r x none ∧ ∀ a ∈ x.expenses r.view, Good v r x ps a

theorem approve_iff (v r x ps) : approve v r x ps = true ↔ Proven v r x ps := by
  simp only [approve,Proven,Bool.and_eq_true,valid_iff,File.joined_iff,checked_iff,
    List.all_eq_true,line_iff,and_assoc]

def read (v : Timing) (r : Reading) (x : File) (ps : List Proof) : List (Bool × Pay.Result) :=
  if approve v r x ps then
    (x.liable.options.filter fun b => Pay.compatible (center r x) (parts r x b) x.paid).map
      fun b => (b,Pay.statement (parts r x b) x.paid)
  else []

theorem reads (v r x ps b z) : (b,z) ∈ read v r x ps ↔
    Proven v r x ps ∧ x.liable.allows b = true ∧ Journal r x b ∧ Account r x b z := by
  cases e : approve v r x ps <;> simp only [read,e,←approve_iff,Bool.false_eq_true,if_false,if_true]
  · simp
  simp only [List.mem_map,List.mem_filter,Evidence.option_iff,journal_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨a,⟨p,q⟩,rfl,h⟩
    exact ⟨True.intro,p,q,(account_iff _ _ _ _ q).mp h⟩
  rintro ⟨_,p,q,h⟩
  exact ⟨b,⟨p,q⟩,rfl,(account_iff _ _ _ _ q).mpr h⟩

theorem every {v r x ps b z} (ok : (b,z) ∈ read v r x ps) (i : Item Invoice) (h : i∈x.bills) :
    ∃ c∈x.charges, c.invoiceKey=i.what.key ∧ Ground v x ps i ∧
      Sound v x ps (x.cost i c) ∧
      (x.line r.view i c).pieces.length = Billing.net r.view (x.cost i c) x.assessed := by
  have k := ((reads ..).mp ok).1
  obtain ⟨c,m,key⟩ := k.2.1.2.2.2.1 i h
  have u := k.2.2.2 _ ((File.expenses_iff ..).mpr ⟨i,h,c,m,key,rfl⟩)
  have l := u.2.2.2.1
  exact ⟨c,m,key,l.2.1,l,u.2.2.2.2.2.1⟩

theorem service {v r x ps b z} (ok : (b,z)∈read v r x ps)
    (i : Item Invoice) (m : i∈x.bills) (nonmaterial : i.what.materials=false) :
    ∃ p∈ps, Confirms x i p ∧ p.act.uid ∉ x.events := by
  obtain ⟨_,_,_,g,_⟩ := every ok i m
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,e⟩ := g
  obtain ⟨p,a,h⟩ := e.resolve_left (by simp [nonmaterial])
  have q := ((reads ..).mp ok).1.1
  exact ⟨p,a,h,(q.2.2.2 p a).1⟩

theorem oldData (r) (x : File) (h : x.order.j.way=.self) : read .later r x [] = InvoiceBook.read r x [] := by
  have u : valid x []=true := by simp [valid,h,EventKeys.distinct]
  have c : complete x []=true := by simp [complete,h,EventKeys.distinct]
  have f : acceptLine .later r x [] = InvoiceBook.acceptLine r x [] := by
    funext a
    simp only [acceptLine,InvoiceBook.acceptLine,sound,InvoiceBook.sound,oldBasis x _ h]
  simp only [read,InvoiceBook.read,approve,approveSet,u,c,f]

end Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Extras
