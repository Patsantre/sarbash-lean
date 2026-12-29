import Dogma.FutureSumMatch



set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Cession.Prospect.Named.General.Sums

def execute (w : Clause) (j : Book) (x : Sale) (t cut seen : Moment) (ok : Bool) (f : Form) (n : Nat) :=
  transfer (rule w) w.terms {seller:=w.terms.seller} j.claims x .each cut seen ok j.complete
    (wires j x t) f n

def run (w : Clause) (j : Book) (x : Sale) (cut seen : Moment) (ok : Bool) (f : Form) (n : Nat) :
    Option Outcome := do
  let t ← whenAt w.terms x x.born
  if find w j x t seen then execute w j x t cut seen ok f n else none

theorem run_iff (w j x cut seen ok f n u) :
    run w j x cut seen ok f n=some u ↔
    whenAt w.terms x x.born=some u.acquired.date ∧
    Found w j x u.acquired.date seen ∧
    execute w j x u.acquired.date cut seen ok f n=some u := by
  unfold run
  simp only [bind,Option.bind_eq_some]
  constructor
  · rintro ⟨t,d,h⟩
    split at h
    · rename_i g
      have a := (origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).1
      cases Option.some.inj (d.symm.trans a)
      exact ⟨d,(find_iff ..).mp g,h⟩
    contradiction
  rintro ⟨d,g,h⟩
  exact ⟨_,d,by rw [if_pos ((find_iff ..).mpr g)];exact h⟩

theorem one (w j x cut seen ok f n u y c r k b m z) (single : w.choice≠.each)
    (h : run w j x cut seen ok f n=some u)
    (l : run w j y c r k b m=some z) : x=y :=
  onlyOne _ _ _ _ _ _ _ _ single ((run_iff ..).mp h).2.1 ((run_iff ..).mp l).2.1

theorem allocated (w j x cut seen ok f n u) (h : run w j x cut seen ok f n=some u) :
    let z := basis j x u.acquired.date
    u.atStart=⟨w.terms.seller,x.born⟩ ∧ u.acquired.party=w.terms.buyer ∧
    u.part.acquired={x.right with b:={x.right.b with creditor:=w.terms.buyer,units:=min z.openAmount n}} ∧
    u.part.prior={x.right with b:={x.right.b with units:=z.openAmount-min z.openAmount n}} ∧
    0<u.part.acquired.b.units ∧ u.part.atDate=u.acquired.date ∧
    z.credited+u.part.prior.b.units+u.part.acquired.b.units=x.right.b.units := by
  have a := ((run_iff ..).mp h).2.2
  obtain ⟨_,_,_,_,_,_,_,q,r⟩ := origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ a
  obtain ⟨z,_,_,bal,y⟩ := carried _ _ _ _ _ _ _ _ _ _ _ _ _ _ a
  have m := (balance_iff ..).mpr bal
  subst z
  exact ⟨q,r,y⟩

theorem quoted (w j x cut seen ok f n u i) (h : run w j x cut seen ok f n=some u)
    (q : w.wording.quantity=some i) (value : w.meaning=.outstanding)
    (date : w.stage=.transfer) :
    i=(basis j x u.acquired.date).openAmount ∧
    u.part.prior.b.units+u.part.acquired.b.units=i ∧ u.part.acquired.b.units=min i n := by
  have a := ((run_iff ..).mp h).2.1
  have b := quantity _ _ _ _ _ a _ q
  have t := a.2.2.2.1
  simp [date,compared] at t
  simp [showAs,value,Live.remaining,t] at b
  obtain ⟨_,_,k,l,_⟩ := allocated _ _ _ _ _ _ _ _ _ h
  rw [k,l]
  simp [b]
  omega
end Dogma.Cession.Prospect.Named.General.Sums
