import Dogma.BillStatement
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Interest.Bonds.More

def existing (b : Bond) := if 0<b.units then some b else none

def rights (p : Period) (curve : Schedule) (ks : List Interval) := do
  let s ← run p curve ks
  let x := due p s
  some (existing x.capital,existing x.charge)

theorem positive (b a) : existing b=some a ↔ 0<b.units ∧ b=a := by
  simp only [existing]
  split <;> simp_all

theorem both (p curve ks a b) : rights p curve ks=some (some a,some b) ↔
    ∃ s, run p curve ks=some s ∧ 0<s.capital ∧ 0<s.balance ∧
         (due p s).capital=a ∧ (due p s).charge=b := by
  simp only [rights,bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq,positive]
  unfold due two
  simp [and_assoc,and_left_comm,and_comm]

theorem separate (p curve ks a b) (h : rights p curve ks=some (some a,some b)) :
    a.key≠b.key ∧ a.deal=b.deal ∧ b.source=a.key ∧ b.basis=.derived a.key ∧
    a.basis≠b.basis ∧ 0<a.units ∧ 0<b.units ∧
    (∃ v d i, v≠d ∧ Owes a d v .doAct (.money i) a.units ∧
                     Owes b d v .doAct (.money i) b.units) ∧
    ∀ e, ¬(a.direct e=true ∧ b.direct e=true) := by
  obtain ⟨s,g,m,l,rfl,rfl⟩ := (both ..).mp h
  obtain ⟨z,t,_⟩ := (audited ..).mp g
  have u := (issue_iff ..).mpr t
  obtain ⟨a1,a2,a3,a4,_,v,d,i,j,_,_,⟨b,c,q,w,_⟩,⟨f,e,o,h',_⟩⟩ := claims _ _ _ u
  have other := (newCharge _ _ _ u).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := t
  refine ⟨a1,a2,a3,a4,other,m,l,⟨v,d,i,j,⟨b,c,q,w,rfl⟩,⟨f,e,o,h',rfl⟩⟩,?_⟩
  rintro r ⟨x,y⟩
  exact a1 (((direct_iff ..).mp x).2.1.symm.trans ((direct_iff ..).mp y).2.1)

end Dogma.Interest.Bonds.More
