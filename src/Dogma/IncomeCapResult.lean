import Dogma.IncomeCap



set_option autoImplicit false
namespace Dogma.IncomeCap
open Personal Personal.Promise Personal.Promise.Triangle
open Backing.Schedule (Plan order)
open Personal.Promise.Receipts (View History)

structure Report where
  sheet : Sheet
  effective : Moment
  limit : Option Nat
  account : Account
  exposed : Nat
  request : Option Suit
  deriving DecidableEq, Repr



def restrictTo (u : Nat) (q : Option Suit) : Target → Option Suit
  | .price => q
  | .only _ _ => if u = 0 then none else q.map fun r => {r with qty := min u r.qty}

def report (w : Papers) (z : View) (u : Nat) : Report :=
  let s := w.creditor.sheet
  ⟨s,date w.deed,(basis w.deed).limit,z.account,u,restrictTo u z.request s.target⟩

def hear (w : Papers) (p : Plan) (t : Moment) (xs : Journal) : Option Report :=
  if attached w p then do
    let v ← Agreed.examine w.deed p t
    let u ← select p t xs v.2.account.openAmount w.creditor.sheet.target
    some (report w v.2 u)
  else none

def Facts (w : Papers) (p : Plan) (t : Moment) (xs : Journal) (n u : Nat) : Prop :=
  Signed w p t ∧ order p t = true ∧ History (account p) p.currency t p.paid ∧
  Received p.price t p.paid n ∧ Base p t xs n u w.creditor.sheet.target

def capped (l : Option Nat) (u : Nat) := min u (l.getD u)

def Claim (w : Papers) (p : Plan) (u : Nat) (r : Suit) : Prop :=
  let b := w.creditor.signed.terms
  0 < u ∧ r = ⟨p.price.creditor,b.third,b.deed,p.price.key,.money p.currency,capped b.limit u⟩



def Answer (w : Papers) (p : Plan) (t : Moment) (xs : Journal) (a : Report) : Prop :=
  ∃ n, Facts w p t xs n a.exposed ∧ Balances p.price.units n a.account ∧
    a.sheet = w.creditor.sheet ∧ a.effective = date w.deed ∧
    a.limit = w.creditor.signed.terms.limit ∧
    ∀ r, a.request = some r ↔ Claim w p a.exposed r

theorem computed (w p t xs a) : hear w p t xs = some a ↔
    attached w p = true ∧ ∃ b z u, Agreed.examine w.deed p t = some (b,z) ∧
    select p t xs z.account.openAmount w.creditor.sheet.target = some u ∧ report w z u = a := by
  cases e : attached w p <;> simp [hear,e,bind,Option.bind_eq_some,and_assoc]
  exact ⟨fun ⟨⟨b,z⟩,u⟩ => ⟨b,z,u⟩, fun ⟨b,z,u⟩ => ⟨(b,z),u⟩⟩

theorem old_balance (o p t b z n) (h : Agreed.examine o p t = some (b,z))
    (r : Received p.price t p.paid n) : z.account = settle p.price.units n := by
  unfold Agreed.examine at h
  split at h <;> try contradiction
  obtain ⟨_,v,_⟩ := (Backing.Schedule.result ..).mp h
  obtain ⟨_,m,g,s,_⟩ := (Receipts.evaluate_iff ..).mp v
  have eq : m = n := ((received_iff ..).mpr g).symm.trans ((received_iff ..).mpr r)
  subst m
  exact ((settle_iff ..).mpr s).symm

theorem covered (w p t xs b z n u) (h : Agreed.examine w.deed p t = some (b,z))
    (r : Received p.price t p.paid n) (s : Base p t xs n u w.creditor.sheet.target)
    (v : Suit) : (report w z u).request = some v ↔ Claim w p u v := by
  have le := within_price _ _ _ _ _ _ r s
  have eq (q : Suit) : z.request = some q ↔ Claim w p (p.price.units - n) q := by
    rw [Agreed.exactAmount _ _ _ _ _ h]
    simp only [OwesUnder,Claim,capped,(received_iff ..).mpr r,
      basis,Papers.deed]
    exact and_congr (by omega) Iff.rfl
  simp only [report]
  cases j : w.creditor.sheet.target with
  | price =>
    rw [j] at s
    change u = p.price.units - n at s
    subst u
    exact eq v
  | only d a =>
    by_cases k : u = 0
    · simp [restrictTo,k,Claim]
    have pos : 0 < u := Nat.pos_of_ne_zero k
    have mul (l : Option Nat) : min u (capped l (p.price.units - n)) = capped l u := by
      cases l <;> simp [capped] <;> omega
    have old := (eq _).mpr ⟨Nat.lt_of_lt_of_le pos le,rfl⟩
    simp only [restrictTo,if_neg k,old,Option.map,Option.some.injEq,mul,Claim,pos,true_and]
    exact eq_comm

theorem exists_iff (w p t xs u) :
    (∃ a, hear w p t xs = some a ∧ a.exposed = u) ↔ ∃ n, Facts w p t xs n u := by
  constructor
  · rintro ⟨a,h,rfl⟩
    obtain ⟨j,b,z,v,k,s,rfl⟩ := (computed ..).mp h
    obtain ⟨g,l,r⟩ := (Agreed.complete ..).mp ⟨b,z,k⟩
    have rx := (received_iff p.price t p.paid _).mp rfl
    rw [old_balance _ _ _ _ _ _ k rx] at s
    exact ⟨_,(signed_iff ..).mp ⟨j,g⟩,l,r,rx,(select_iff ..).mp s⟩
  rintro ⟨n,j,l,r,rx,q⟩
  obtain ⟨e,g⟩ := (signed_iff ..).mpr j
  obtain ⟨b,z,k⟩ := (Agreed.complete ..).mpr ⟨g,l,r⟩
  refine ⟨report w z u,(computed ..).mpr ⟨e,b,z,u,k,?_,rfl⟩,rfl⟩
  rw [old_balance _ _ _ _ _ _ k rx]
  exact (select_iff ..).mpr q

theorem sound (w p t xs a) (h : hear w p t xs = some a) : Answer w p t xs a := by
  obtain ⟨n,f⟩ := (exists_iff ..).mp ⟨a,h,rfl⟩
  obtain ⟨_,b,z,u,g,_,rfl⟩ := (computed ..).mp h
  have r := f.2.2.2.1
  exact ⟨n,f,(settle_iff ..).mp (old_balance _ _ _ _ _ _ g r).symm,
    rfl,rfl,rfl,covered _ _ _ _ _ _ _ _ g r f.2.2.2.2⟩

theorem hear_iff (w p t xs a) : hear w p t xs = some a ↔ Answer w p t xs a := by
  refine ⟨sound _ _ _ _ _,?_⟩
  rintro ⟨n,f,ac,s,d,l,req⟩
  obtain ⟨m,h,e⟩ := (exists_iff ..).mpr ⟨n,f⟩
  obtain ⟨i,f',ac',s',d',l',req'⟩ := sound _ _ _ _ _ h
  have ni : i = n :=
    ((received_iff ..).mpr f'.2.2.2.1).symm.trans ((received_iff ..).mpr f.2.2.2.1)
  subst i
  have same := ((settle_iff ..).mpr ac').symm.trans ((settle_iff ..).mpr ac)
  have rq : m.request = a.request := by
    rw [e] at req'
    cases g : m.request with
    | some v => exact ((req v).mpr ((req' v).mp g)).symm
    | none =>
      cases k : a.request with
      | none => rfl
      | some v => exact g.symm.trans ((req' v).mpr ((req v).mp k))
  have ma : m = a := by
    cases m; cases a
    exact Report.mk.injEq .. |>.mpr ⟨s'.trans s.symm,d'.trans d.symm,l'.trans l.symm,same,e,rq⟩
  exact ma ▸ h

theorem demand_iff (w p t xs r) :
    (∃ a, hear w p t xs = some a ∧ a.request = some r) ↔
    ∃ n u, Facts w p t xs n u ∧ Claim w p u r := by
  constructor
  · rintro ⟨a,h,g⟩
    obtain ⟨n,f,_,_,_,_,rq⟩ := sound _ _ _ _ _ h
    exact ⟨n,_,f,(rq r).mp g⟩
  rintro ⟨n,u,f,g⟩
  obtain ⟨a,h,rfl⟩ := (exists_iff ..).mpr ⟨n,f⟩
  obtain ⟨_,_,_,_,_,_,rq⟩ := sound _ _ _ _ _ h
  exact ⟨a,h,(rq r).mpr g⟩

theorem refusal (w p t xs) : hear w p t xs = none ↔ ¬ ∃ n u, Facts w p t xs n u := by
  constructor
  · rintro h ⟨n,u,g⟩
    obtain ⟨a,k,_⟩ := (exists_iff ..).mpr ⟨n,g⟩
    rw [h] at k
    contradiction
  intro h
  cases g : hear w p t xs with
  | none => rfl
  | some a =>
    obtain ⟨n,k,_⟩ := sound _ _ _ _ _ g
    exact False.elim (h ⟨n,a.exposed,k⟩)

theorem motives (w p t xs m f) :
    hear {w with reason := m, side := f} p t xs = hear w p t xs := rfl


def whole (o : Writing) (p : Plan) (revision : Nat) : Papers :=
  let s : Sheet := ⟨revision,p.signatures.draft,.price⟩
  ⟨⟨o.beneficiary,s⟩,⟨o.giver,s⟩,.personal o.motive,o.side⟩

def view (a : Report) : View := ⟨a.account,a.request⟩

theorem price_view (w p t xs) (h : attached w p = true) (s : w.creditor.sheet.target = .price) :
    (hear w p t xs).map view = (Agreed.examine w.deed p t).map Prod.snd := by
  simp only [hear,h,if_true,s,select]
  cases Agreed.examine w.deed p t <;> simp [bind,Option.bind,view,report,s,restrictTo]

theorem legacy (o p t rev xs) :
    (hear (whole o p rev) p t xs).map view = (Agreed.examine o p t).map Prod.snd := by
  have a : attached (whole o p rev) p = true := by simp [attached,whole]
  exact price_view _ _ _ _ a rfl

end Dogma.IncomeCap
