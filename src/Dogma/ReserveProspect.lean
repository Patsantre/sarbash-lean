import Dogma.ReservePosition



set_option autoImplicit false
namespace Dogma.Reserve.Prospect
open Obligations.SecurityPayment (Basis)

structure Terms where
  pact : Pact
  datedAt : Moment
  currency : Key
  size : Nat
  kind : Basis
  deriving DecidableEq

def funded (s : Terms) (f : Wire) (t : Moment) :=
  given s.pact f t && s.pact.asset==.money s.currency && s.datedAt.through f.time &&
    s.size==f.sent && eligible (.money s.currency) s.kind

def Established (s : Terms) (f : Wire) (t : Moment) :=
  s.pact.agreed=true ∧ s.pact.giver≠s.pact.holder ∧
  s.pact.asset=.money s.currency ∧ f.deal=s.pact.deal ∧ f.payer=s.pact.giver ∧
  f.payee=s.pact.holder ∧ f.asset=.money s.currency ∧ s.datedAt.through f.time=true ∧
  f.time.through t=true ∧ f.time.through s.pact.untilDay=true ∧
  s.size=f.sent ∧ 0<f.sent ∧ s.kind≠.delivery

theorem types (c k) : eligible (.money c) k=true ↔ k≠.delivery := by
  cases k <;> simp [eligible]

theorem opening (s f t) : funded s f t=true ↔ Established s f t := by
  simp only [funded,Established,Bool.and_eq_true,given_iff,beq_iff_eq,types]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b,_,d,p,q,c,u,v,n⟩,m⟩,e⟩,z⟩,k⟩
    exact ⟨a,b,m,d,p,q,c.trans m,e,u,v,z,n,k⟩
  · rintro ⟨a,b,m,d,p,q,c,e,u,v,z,n,k⟩
    exact ⟨⟨⟨⟨⟨a,b,by rw [m]; rfl,d,p,q,c.trans m.symm,u,v,n⟩,m⟩,e⟩,z⟩,k⟩


def openingEntry (s : Terms) (f : Wire) (t : Moment) :=
  if funded s f t then ordinary s.pact f t else none

theorem secured (s f t) :
    openingEntry s f t=some (s.pact.holder,s.pact.giver,0,false,false) ↔ Established s f t := by
  rw [← opening]
  cases k : funded s f t with
  | false => simp [openingEntry,k]
  | true =>
    have h := k
    simp only [funded,Bool.and_eq_true] at h
    simp [openingEntry,k,ordinary,h.1.1.1.1]

def fits (s : Terms) (x : File) :=
  x.pact==s.pact && x.due.basis==s.kind && matchClaim s.pact x.due

def provision (s : Terms) (x : File) (t : Moment) :=
  funded s x.funding t && fits s x

def applyTo (s : Terms) (x : File) (r : Reading) (v : Illustration) (t : Moment) :=
  if provision s x t then some (draw r v x t) else none

theorem terms (s x t) : provision s x t=true ↔
    Established s x.funding t ∧ x.pact=s.pact ∧ x.due.basis=s.kind ∧
    x.due.id=s.pact.debt ∧ x.due.debtor=s.pact.giver ∧ x.due.creditor=s.pact.holder ∧
    x.due.asset=s.pact.asset ∧ eligible x.due.asset x.due.basis=true := by
  simp [provision,opening,fits,matchClaim,and_assoc]

theorem charge (s x r v t n) (p : 0<n) :
    applyTo s x r v t=some n ↔
      provision s x t=true ∧ Used r v x t ∧ min x.funding.sent x.due.amount=n := by
  cases a : provision s x t <;> simp [applyTo,a,draw_iff _ _ _ _ _ p]

theorem notYet {s x t} (h : provision s x t=true) (later : t.earlier x.born=true) (r v) :
    applyTo s x r v t=some 0 := by
  have k : covered r v x t=false := by
    rw [Bool.eq_false_iff,Ne,covered_iff]
    rintro ⟨_,_,_,_,_,_,_,_,_,_,u,w,_⟩
    simp only [Moment.before_iff,Moment.through_iff] at u w later
    omega
  simp [applyTo,h,draw,k]

def deferred (s : Terms) (a : Nat) : Claim :=
  ⟨s.pact.debt,s.pact.giver,s.pact.holder,.money s.currency,a,s.kind⟩
def future (s : Terms) (f : Wire) (a : Nat) (u : Moment) : File :=
  ⟨s.pact,f,deferred s a,u,false,⟨s.pact.deal,s.pact.event,u⟩,none⟩

theorem possible (s f t a u) (ok : Established s f t)
    (after : t.earlier u=true) (byEnd : u.through s.pact.untilDay=true) :
    let x := future s f a u
    openingEntry s f t=some (s.pact.holder,s.pact.giver,0,false,false) ∧
    (∀ r v, applyTo s x r v t=some 0) ∧
    applyTo s x .automatic .independent u=some (min f.sent a) ∧
    applyTo s x .exercise .independent u=some 0 := by
  have old := (opening ..).mpr ok
  have h := ok
  obtain ⟨w,b,m,d,y,z,c,e,p,last,j,n,k⟩ := h
  have le : f.time.through u=true := by
    simp only [Moment.before_iff,Moment.through_iff] at p after ⊢; omega
  have new : funded s f u=true := (opening ..).mpr ⟨w,b,m,d,y,z,c,e,le,last,j,n,k⟩
  have a1 : matchClaim s.pact (deferred s a)=true := by
    simp [matchClaim,deferred,m,types,k]
  have a2 (l) (o : funded s f l=true) : provision s (future s f a u) l=true := by
    simp [provision,fits,future,o,a1]; rfl
  have g : given s.pact f u=true := by
    simp only [funded,Bool.and_eq_true] at new;exact new.1.1.1.1
  have use : covered .automatic .independent (future s f a u) u=true := by
    simp [covered,future,g,a1,occurs,Moment.inside,le,byEnd,allows,enables,
      show u.through u=true from by simp [Moment.through]]
  refine ⟨(secured ..).mpr ok,notYet (a2 t old) after,?_,?_⟩
  · simp [applyTo,a2 u new,draw,use]; rfl
  · have no : covered .exercise .independent (future s f a u) u=false := by
      simp [covered,future,enables,Option.any]
    simp [applyTo,a2 u new,draw,no]
end Dogma.Reserve.Prospect
