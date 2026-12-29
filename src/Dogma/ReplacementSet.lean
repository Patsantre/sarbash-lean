import Dogma.ReplacementInvoice



set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook
open Rights (Expense)
open Shares (Part Units)

def acceptLine (r : Reading) (x : File) (us : List Use) (a : Expense) :=
  let s := x.slice r (some a)
  (x.order.rule != Rule.synopsis && Rights.supports s && EventKeys.distinct (Rights.names s) &&
    (sound x us a.cost && EventKeys.distinct a.pieces &&
      a.pieces.length == Billing.net r.view a.cost x.assessed) &&
    s.others.all (Rights.linked s)) && Pay.steady s x.seen x.refunds

def Good (r : Reading) (x : File) (us : List Use) (a : Expense) :=
  let s := x.slice r (some a)
  x.order.rule ≠ Rule.synopsis ∧ Rights.supports s = true ∧ EventKeys.Unique (Rights.names s) ∧
    Sound x us a.cost ∧ EventKeys.Unique a.pieces ∧
    a.pieces.length = Billing.net r.view a.cost x.assessed ∧
    (∀ l ∈ s.others, Interest (breach x.order.c) x.assessed l.loss ∧
      l.loss.currency = x.order.c.unit ∧ EventKeys.Unique l.pieces ∧ l.pieces.length = l.loss.units) ∧
    Pay.Stable s x.seen x.refunds

theorem line_iff (r x us a) : acceptLine r x us a = true ↔ Good r x us a := by
  simp only [acceptLine,Good,Bool.and_eq_true,bne_iff_ne,EventKeys.distinct_iff,
    sound_iff,beq_iff_eq,List.all_eq_true,Rights.harm,Pay.current,and_assoc]
  rfl

theorem legacyLine (r x a) (w : x.order.j.way = .self) :
    acceptLine r x [] a = checked r x (some a) := by
  unfold acceptLine sound
  simp only [oldBill _ _ w]
  rfl

def approveSet (r : Reading) (x : File) (us : List Use) :=
  complete x us && x.joined && checked r x none &&
    (x.expenses r.view).all (acceptLine r x us)

def Proven (r : Reading) (x : File) (us : List Use) :=
  Complete x us ∧ x.Joined ∧ Checked r x none ∧
    ∀ a ∈ x.expenses r.view, Good r x us a

theorem admit_iff (r x us) : approveSet r x us = true ↔ Proven r x us := by
  simp only [approveSet,Proven,Bool.and_eq_true,complete_iff,File.joined_iff,checked_iff,
    List.all_eq_true,line_iff,and_assoc]

theorem old (r x) (w : x.order.j.way = .self) : approveSet r x [] = verify r x := by
  have eq : acceptLine r x [] = (fun a => checked r x (some a)) :=
    funext (fun a => legacyLine r x a w)
  have c : complete x [] = true := by simp [complete,w,EventKeys.distinct]
  simp [approveSet,verify,eq,c,w]

def read (r : Reading) (x : File) (us : List Use) : List (Bool × Pay.Result) :=
  if approveSet r x us then
    (x.liable.options.filter fun b => Pay.compatible (center r x) (parts r x b) x.paid).map
      fun b => (b,Pay.statement (parts r x b) x.paid)
  else []

theorem legacy (r x) (w : x.order.j.way = .self) : read r x [] = answers r x := by
  rw [read,old r x w,answers]

theorem reads (r x us b z) : (b,z) ∈ read r x us ↔
    Proven r x us ∧ x.liable.allows b = true ∧ Journal r x b ∧ Account r x b z := by
  cases e : approveSet r x us <;> simp only [read,e,←admit_iff,Bool.false_eq_true,if_false,if_true]
  · simp
  simp only [List.mem_map,List.mem_filter,Evidence.option_iff,journal_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨a,⟨p,q⟩,rfl,h⟩
    exact ⟨True.intro,p,q,(account_iff _ _ _ _ q).mp h⟩
  rintro ⟨_,p,q,h⟩
  exact ⟨b,⟨p,q⟩,rfl,(account_iff _ _ _ _ q).mpr h⟩

theorem every {r x us b z} (ok : (b,z) ∈ read r x us) (i : Item Billing.Invoice)
    (h : i ∈ x.bills) :
    ∃ c ∈ x.charges, c.invoiceKey = i.what.key ∧
      Supported x us i ∧ Sound x us (x.cost i c) ∧
      (x.line r.view i c).pieces.length = Billing.net r.view (x.cost i c) x.assessed := by
  have k := ((reads ..).mp ok).1
  obtain ⟨c,m,key⟩ := k.2.1.2.2.2.1 i h
  have u := k.2.2.2 _ ((File.expenses_iff ..).mpr ⟨i,h,c,m,key,rfl⟩)
  have l := u.2.2.2.1
  exact ⟨c,m,key,l.2.1,l,u.2.2.2.2.2.1⟩

end Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook
