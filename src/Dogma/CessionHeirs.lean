import Dogma.CessionMailBridge
import Obligations.UniversalSuccession
import Dogma.MortalCessionTests
set_option autoImplicit false
namespace Dogma.Cession.Heirs
open Obligations.ClaimTransfer.Statutory (Entitlement Succession priorPrincipal)
abbrev Case := Succession Key Person Object
abbrev Piece := Entitlement Key Person × Nat
def whenOf (f : Case) : Moment :=
  let m := f.ledger.proposal.move.effective
  ⟨m.day,m.withinDay⟩




def event (r : Right) (f : Case) (p : Piece) (t : Moment) : Event :=
  ⟨⟨p.1.id,r.b.deal,r.b.key,r.b.debtor,r.b.creditor,p.1.successor,whenOf f⟩,
    .statute true true p.1.successor p.2,some t⟩

def give (r : Right) (f : Case) (p : Piece) (t : Moment) :=
  (change r (event r f p t) t true).map Share.acquired

def same (f : Case) (r : Right) :=
  let a := Archive.claim r
  let b := f.ledger.claim
  a.id==b.id && a.debtor==b.debtor && a.creditor==b.creditor && a.item==b.item &&
    a.quantity==b.quantity && a.monetary==b.monetary && a.character==b.character

theorem same_iff (f r) : same f r=true ↔ Archive.claim r=f.ledger.claim := by
  unfold same
  cases Archive.claim r
  cases f.ledger.claim
  simp [and_assoc]

def suitable (f : Case) (r : Right) (n : Nat) (p q : Piece) :=
  same f r && Foreign.cashBond r.b &&
    f.ledger.completeThrough.before (Archive.clock (whenOf f))==false &&
    f.ledger.opening.before (Archive.clock (whenOf f)) &&
    p.1.id != q.1.id && p.1.successor != q.1.successor &&
    decide (0<p.2 ∧ 0<q.2 ∧ p.2+q.2=n ∧ n≤r.b.units)

def divide (f : Case) (r : Right) (t : Moment) := do
  let n ← (priorPrincipal f.ledger).toOption
  let [p,q] ← (f.partition (Archive.clock t)).toOption | none
  if suitable f r n p q then
    let w := {r with b:={r.b with units:=n}}
    let a ← give w f p t
    let b ← give w f q t
    some (a,b)
  else none

def Division (f : Case) (r : Right) (t : Moment) (a b : Right) :=
  ∃ n p q, (priorPrincipal f.ledger).toOption=some n ∧
    (f.partition (Archive.clock t)).toOption=some [p,q] ∧ suitable f r n p q=true ∧
    let w := {r with b:={r.b with units:=n}}
    give w f p t=some a ∧ give w f q t=some b

theorem divide_iff (f r t a b) : divide f r t=some (a,b) ↔ Division f r t a b := by
  cases h : (priorPrincipal f.ledger).toOption with
  | none => simp [Division,divide,h]
  | some n =>
    cases j : (f.partition (Archive.clock t)).toOption with
    | none => simp [Division,divide,h,j]
    | some xs =>
      rcases xs with _|⟨p,_|⟨q,_|⟨z,zs⟩⟩⟩ <;> simp [Division,divide,h,j]
      cases y : suitable f r n p q <;>
        simp [y,Option.bind_eq_some,and_assoc]

theorem result {r f p t a} (j : give r f p t=some a) (d : p.2≤r.b.units) :
    a.b={r.b with units:=p.2,creditor:=p.1.successor} ∧ a.terms=r.terms := by
  obtain ⟨s,g,rfl⟩ := Option.map_eq_some.mp j
  obtain ⟨_,_,_,_,_,_,_,_,_,w,_⟩ := (change_iff ..).mp g
  rw [w]
  simp [count,event,Nat.min_eq_right d]

theorem conserved {f r t a b} (ok : divide f r t=some (a,b)) :
    (priorPrincipal f.ledger).toOption=some (a.b.units+b.b.units) ∧
    a.b.creditor≠b.b.creditor ∧ a.b.debtor=r.b.debtor ∧ b.b.debtor=r.b.debtor ∧
    a.terms=r.terms ∧ b.terms=r.terms ∧ 0<a.b.units ∧ 0<b.b.units := by
  obtain ⟨n,p,q,h,_,u,j,k⟩ := (divide_iff ..).mp ok
  simp only [suitable,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at u
  obtain ⟨⟨_,d⟩,i,o,y,_⟩ := u
  obtain ⟨a1,a2⟩ := result j (show p.2≤n by omega)
  obtain ⟨b1,b2⟩ := result k (show q.2≤n by omega)
  simp [a1,b1,a2,b2,h,d,y,i,o]
end Dogma.Cession.Heirs
