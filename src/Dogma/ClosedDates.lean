import Dogma.ClosedRate


set_option autoImplicit false
namespace Dogma.Redress.ForcedUse.Bank

theorem access (x t) : Informed x t ↔
    ∃ m, x.message=some m ∧ m.deal=(bond x).deal ∧ m.what.key=(bond x).key ∧
    m.what.owner=(bond x).creditor ∧ m.what.toParty=(bond x).debtor ∧
    m.what.bank=x.next.institution ∧ m.what.account=x.next.clientAccount ∧ live x m=true ∧
    m.what.sent.through m.time=true ∧ m.time.through t=true ∧ x.opened.through t=true := by
  simp [Informed,correct,usable,timeOf,and_assoc]

theorem firstBlock (x n t) (h : form x=true) (knownCut : t.through x.cut=true) :
    Delay.prevents (calendar x) n t=true ↔ n<(bond x).units ∧ enough x=true ∧
      x.sole=true ∧ x.closed.through t=true ∧ (returnFrom x).through t=true ∧ ¬Informed x t := by
  rw [blocks _ _ _ h knownCut]
  simp [beginAt,timeOf,and_assoc]

theorem advised (x e) (h : inOrder x=true) (a : asOf x=some e) :
    (returnFrom x).through e.time=true ∧ x.closed.through e.time=true ∧
    x.opened.through e.time=true ∧ ∃ m, x.message=some m ∧ m.uid≠e.uid ∧
      m.time.earlier e.time=true ∧ correct x m=true := by
  obtain ⟨_,_,b,⟨m,o,k,p⟩,r,j,d,f⟩ := afterNotice _ h _ a
  have u := (timeOf ..).mp b
  have w := (timeOf ..).mp p
  have y := Option.some.inj (j.symm.trans o)
  exact ⟨u.2,u.1,w.2,r,j,d,f,by rw [y];exact k⟩

theorem noNotice (x t) (w : t.earlier x.opened=true) :
    ¬Informed x t := by
  rintro ⟨m,_,_,u⟩
  have a := ((timeOf ..).mp u).2
  rw [Moment.before_iff] at w
  rw [Moment.through_iff] at a
  omega

theorem different (x : Loan) (m) (h : x.message=some m) (a : x.terms=.onSending)
    (j : m.what.sent.earlier x.opened=true) (t) : ¬Informed x t := by
  rintro ⟨r,mr,c,_⟩
  have e := Option.some.inj (mr.symm.trans h)
  subst r
  simp [correct,live,a,and_assoc] at c
  have o := c.2.2.2.2.2.2.1
  rw [Moment.through_iff] at o
  rw [Moment.before_iff] at j
  omega
end Dogma.Redress.ForcedUse.Bank
