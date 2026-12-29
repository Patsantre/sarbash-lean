import Dogma.RentPeriods
import Dogma.EndIdentification




set_option autoImplicit false
namespace Dogma.EndScope.Measure

theorem proper (r a bs e t) (h : finish .act r a bs e (whole a) t=some 0) :
    (∃ s n, finish .act r a bs e s t=some n ∧ 0<n) ↔
      a.divisibleAct=true ∧ 2≤a.bond.units := by
  obtain ⟨_,_,act,link,_⟩ := (finish_iff ..).mp h
  constructor
  · rintro ⟨s,n,k,p⟩
    obtain ⟨⟨_,_,d⟩,q,_,_,m⟩ := (finish_iff ..).mp k
    exact ⟨(d (by omega)).1,by omega⟩
  · rintro ⟨d,pos⟩
    refine ⟨⟨0,1⟩,a.bond.units-1,(finish_iff ..).mpr ?_,by omega⟩
    refine ⟨?_,by decide,act,link,?_⟩
    · simp [Portion,d]; omega
    · simp; omega

def fine (a : Obligation) (d : Nat) :=
  {a with bond:={a.bond with units:=a.bond.units*d}}

def share (a : Obligation) (k : Nat) : Segment := ⟨0,a.bond.units*k⟩

theorem rational (r a bs e t) (h : finish .act r a bs e (whole a) t=some 0)
    (div : a.divisibleAct=true) (k d : Nat) (pos : 0<k) (part : k<d) :
    finish .act r (fine a d) bs e (share a k) t=some (a.bond.units*(d-k)) ∧
    0<a.bond.units*(d-k) ∧ 0<a.bond.units*k ∧
    (a.bond.units*k)*d=(fine a d).bond.units*k := by
  obtain ⟨_,nz,act,link,_⟩ := (finish_iff ..).mp h
  change 0<a.bond.units at nz
  have p := Nat.mul_pos nz pos
  have gt := Nat.mul_lt_mul_of_pos_left part nz
  refine ⟨(finish_iff ..).mpr ?_,Nat.mul_pos nz (by omega),p,?_⟩
  · refine ⟨?_,p,act,link,?_⟩
    · simp [Portion,fine,share,div]; omega
    · change a.bond.units*(d-k)+(a.bond.units*k-0)=a.bond.units*d
      rw [Nat.mul_sub_left_distrib]
      omega
  · simp only [fine,Nat.mul_assoc,Nat.mul_comm k d]

theorem purpose (v d e t u z) :
    Identification.remains v d e t {u with debt:={u.debt with goal:=z}}=
      Identification.remains v d e t u := by
  rfl

namespace Test
def one := contract 7 1 true
def p := authority one .mutual .agreement
def evaluate (a : Obligation) (s : Segment) :=
  finish .act .express a [p] (event one .mutual) s ⟨12,0⟩

theorem third :
    evaluate one (whole one)=some 0 ∧ evaluate one ⟨0,0⟩=none ∧
    evaluate (fine one 3) (share one 1)=some 2 ∧
    evaluate (fine one 3) (share one 2)=some 1 ∧
    evaluate (fine {one with divisibleAct:=false} 3) (share one 1)=none ∧
    evaluate {one with goal:=.changed} (whole one)=some 0 ∧
    finish .act .express {one with goal:=.achieved} [] (event one .mutual)
      (whole one) ⟨12,0⟩=none := by
  repeat' first | apply And.intro | rfl

end Test
end Dogma.EndScope.Measure
