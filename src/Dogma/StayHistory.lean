import Dogma.PleaOffset
import Dogma.ThirdOffset

set_option autoImplicit false
namespace Dogma.Personal.Stop
open Secondary.Means (Reading could)
open Offset (Pair Eligible single sheet Consumed one_iff)

inductive By where | creditor | debtor
  deriving DecidableEq, Repr



def order (p : Pair) : By → Pair
  | .creditor => p
  | .debtor => {p with active:=p.passive,passive:=p.active}

def posted (v : Offset.Reading) (p : Pair) (t : Moment) (who : By) : Nat :=
  ((single v (order p who) t).map Offset.Bal.net).getD 0

theorem posted_history (v p t who n) (pos : 0<n) :
    posted v p t who=n ↔ Eligible v (order p who) t ∧
      n=min (min p.active.b.units p.passive.b.units) p.notice.what.amount := by
  have amount (z) (h : single v (order p who) t=some z) :
      z.net=min (min p.active.b.units p.passive.b.units) p.notice.what.amount := by
    obtain ⟨_,_,_,_,_,_,_,_,_⟩ := (one_iff ..).mp h
    cases who <;> simp only [sheet,order,Offset.Assets.start] at * <;> omega
  cases h : single v (order p who) t with
  | some z =>
    have ok := ((one_iff ..).mp h).1
    simp [posted,h,ok,amount _ h,eq_comm]
  | none =>
    simp only [posted,h,Option.map,Option.getD,iff_false_left (show ¬ 0=n from by omega)]
    rintro ⟨ok,m⟩
    have witness : ∃ z, single v (order p who) t=some z := by
      refine ⟨⟨(order p who).passive.b.units-n,(order p who).active.b.units-n,0,n⟩,
        (one_iff ..).mpr ⟨ok,n,pos,?_⟩⟩
      cases who <;> simp only [sheet,order,Offset.Assets.start,true_and] <;> omega
    obtain ⟨z,q⟩ := witness
    rw [h] at q
    cases q



def byNotice (p : Pair) : By :=
  if p.notice.what.fromParty=p.active.b.creditor then .creditor else .debtor

theorem direction (v p t who) (h : Eligible v (order p who) t) : byNotice p=who := by
  have sender := h.1.2.1
  have recipient := h.1.2.2.1
  have unequal := h.1.2.2.2.2.2.1
  cases who with
  | creditor => exact if_pos sender
  | debtor =>
    change p.notice.what.toParty=p.active.b.creditor at recipient
    apply if_neg
    rw [←recipient];exact unequal

theorem oneSender (v p t n) (pos : 0<n) :
    posted v p t (byNotice p)=n ↔ ∃ who, posted v p t who=n := by
  constructor
  · intro h; exact ⟨_,h⟩
  · rintro ⟨who,h⟩
    rw [direction _ _ _ _ ((posted_history _ _ _ _ _ pos).mp h).1]
    exact h

theorem remains (v p) (t s : Moment) (n : Nat) (pos : 0<n)
    (entry : posted v p t (byNotice p)=n) (after : t.through s=true) :
    posted v p s (byNotice p)=n := by
  obtain ⟨⟨i,d,o,l,k,a,b,c,e⟩,r⟩ := (posted_history _ _ _ _ _ pos).mp entry
  refine (posted_history _ _ _ _ _ pos).mpr ⟨⟨i,d,o,l,k,a,b,?_,e⟩,r⟩
  simp only [Moment.through,Bool.or_eq_true,beq_iff_eq] at c after ⊢
  rcases after with rfl|g
  · exact c
  rcases c with eq|f
  · exact .inr (eq.symm ▸ g)
  · exact .inr (Moment.trans f g)

structure History where
  used : Nat
  reverseLeft : Nat
  stay : Account
  deriving Repr, DecidableEq

def atCut (v : Offset.Reading) (r : Reading) (w : FilePolicy)
    (p : Pair) (a : Secondary.Relation) (t : Moment) :=
  if coveredPair p a t then
    let u := posted v p t (byNotice p)
    let left := p.passive.b.units-u
    some (History.mk u left (sized .balance r w a.bound (a.debt.units-u) (if could a v p t then left else 0)))
  else none

theorem day_iff (v r w p a t z) :
    atCut v r w p a t=some z ↔
      coveredPair p a t=true ∧ z.used=posted v p t (byNotice p) ∧
      z.reverseLeft=p.passive.b.units-z.used ∧
      z.stay=sized .balance r w a.bound (a.debt.units-z.used) (if could a v p t then z.reverseLeft else 0) := by
  cases z
  cases h : coveredPair p a t <;> simp [atCut,h]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩;exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩;exact ⟨rfl,rfl,rfl⟩

theorem debtLeft (v r w p a t z) (ok : atCut v r w p a t=some z) :
    z.stay.debt+z.used=a.debt.units ∧ z.reverseLeft+z.used=p.passive.b.units ∧
      z.stay.withheld ≤ z.stay.debt := by
  obtain ⟨k,u,d,a1⟩ := (day_iff ..).mp ok
  have same : p.active.b=a.debt := by simp [coveredPair,and_assoc] at k;exact k.1
  have lim : z.used ≤ min a.debt.units p.passive.b.units := by
    by_cases b : 0<z.used
    · have e := ((posted_history v p t (byNotice p) _ b).mp u.symm).2
      rw [same] at e;omega
    omega
  rw [a1]
  simp only [sized,quote]
  omega
theorem stable (v r w p a t s z y) (h : atCut v r w p a t=some z)
    (later : t.through s=true) (k : atCut v r w p a s=some y) (paid : 0<z.used) :
    y.used=z.used ∧ y.stay.debt=z.stay.debt ∧ y.reverseLeft=z.reverseLeft := by
  have p1 := (day_iff ..).mp h
  have p2 := (day_iff ..).mp k
  have same := p2.2.1.trans (remains v p t s z.used paid p1.2.1.symm later)
  have r1 := debtLeft _ _ _ _ _ _ _ h
  have r2 := debtLeft _ _ _ _ _ _ _ k
  omega

namespace Dated
def record (q : Nat) (first last : Option Moment) (got : Option Moment)
    (who := By.creditor) : Pair :=
  let p := claims 30 false
  let l := if who=.creditor then p.notice else (across p).notice
  {p with active:={p.active with expiry:=first},passive:={p.passive with expiry:=last},notice:={l with what:={l.what with amount:=q,received:=got}}}
def result (p : Pair) (w := Offset.Prescription.both)
    (r := Reading.uncovered) (t := Moment.mk 11 1) :=
  (atCut {expiry:=w} r .mayFile p (party p) t).map
    fun z => (z.used,z.stay.debt,z.reverseLeft,z.stay.withheld)
def old := some (Moment.mk 10 0)
def expired := some (Moment.mk 10 2)
def at10 := some date
theorem changes :
    result (record 30 expired none at10)=some (30,70,0,0) ∧
    result (record 30 expired none (some ⟨10,3⟩))=some (0,100,30,0) ∧
    result (record 30 none old none)=some (0,100,30,0) ∧
    result (record 30 none old none) .author=some (0,100,30,30) ∧
    result (record 30 none old at10) .author=some (30,70,0,0) ∧
    result (record 30 none old at10 .debtor) .author=some (0,100,30,30) ∧
    result (record 30 old none at10 .debtor) .author=some (30,70,0,0) ∧
    result (record 10 none none at10)=some (10,90,20,20) ∧
    result (record 10 none none at10 .debtor) .both=some (10,90,20,20) ∧
    result (record 30 none none none) .both .exhaust=some (0,100,30,100) ∧
    result (record 30 none none none) .both .complete=some (0,100,30,0) ∧
    result (record 30 none none (some ⟨11,2⟩))=some (0,100,30,30) ∧
    result (record 30 none none (some ⟨11,2⟩)) .both .uncovered ⟨11,2⟩=
      some (30,70,0,0) := by
  repeat' first | apply And.intro | rfl
def stranger : Pair :=
  let v := record 30 none none at10
  {v with notice:={v.notice with what:={v.notice.what with fromParty:=5}}}
theorem fixed :
    result stranger=some (0,100,30,30) ∧
    result (record 30 expired none at10) .both .uncovered ⟨30,0⟩=some (30,70,0,0) ∧
    result (record 30 none none at10 .debtor)=some (30,70,0,0) := by
  repeat' first | apply And.intro | rfl
end Dated
end Dogma.Personal.Stop
