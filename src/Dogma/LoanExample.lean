import Dogma.InterestLedger
import Dogma.Rate2016


set_option autoImplicit false
namespace Dogma.Interest.LoanExample
open Components

def record (p q : Activity) (a : Option Amount.Agreement)
    (wish : Option Amount.Sequence) : File :=
  {c:={bond:=Amount.loan 1000,debtor:=p,creditor:=q,purpose:=.loan,contract:=.includeFee},
   split:=Amount.awarded,instruction:=wish,agreement:=a,events:=[Amount.event 2 2 600]}
def model : Model := ⟨.agreementPreferred,.specified 2,.fixedLast⟩

theorem contractual (p q a wish) :
    title model.scope (record p q a wish).c=.specialContract := rfl

theorem allocated (p q a wish d) (h : 2≤d) :
    atClose .fixedLast (record p q a wish) d=Amount.m0942 a none := by
  let f := record p q a wish
  have dt : (Amount.event 2 2 600).time.through ⟨d,2⟩=true := by
    change (Moment.mk 1 2).through ⟨d,2⟩=true
    rw [Moment.through_iff]
    dsimp only
    omega
  have paid : Amount.accepted f.c.bond ⟨d,position f.events⟩ f.events=[600] := by
    change Amount.accepted (Amount.loan 1000) ⟨d,2⟩ [Amount.event 2 2 600]=[600]
    simp only [Amount.accepted,List.filter,dt]
    rfl
  change atClose .fixedLast f d=_
  simp only [atClose,Amount.credit,Amount.file,paid]
  rfl

theorem bothOrders (p q wish d) (h : 2≤d) :
    atClose .fixedLast (record p q none wish) d=some ⟨0,0,400,0⟩ ∧
    atClose .fixedLast (record p q (some Amount.first) wish) d=some ⟨100,300,0,0⟩ := by
  rw [allocated _ _ _ _ d h,allocated _ _ _ _ d h]
  exact ⟨Amount.judgment.2.1,Amount.judgment.2.2.2.1⟩

theorem byCapital (f : File) (n days r : Nat) (curve : Schedule)
    (live : liable (title model.scope f.c)=true)
    (order : Trace.ordered f.events=true) (sum : f.split.parts.total=f.c.bond.units)
    (different : f.c.bond.debtor≠f.c.bond.creditor)
    (out : ∀ i, 2≤i → outstanding .fixedLast f i=some n) :
    fee model f ⟨0,1,2+days⟩ (.agreed r) curve=some (days*(n*r)) := by
  have e : first f.c ⟨0,1,2+days⟩ model.start=2 := rfl
  simp only [fee,e,live,order,sum,beq_self_eq_true,(bne_iff_ne ..).mpr different,
    Bool.and_self, Bool.true_and,decide_eq_true (Nat.le_add_right 2 days),if_true,
    Nat.add_sub_cancel_left]
  apply Overdue.block
  intro i h _
  by_cases z : n=0
  · exact Or.inl ⟨by simpa [z] using out i h, by simp [z]⟩
  · exact Or.inr ⟨n,r,out i h,Nat.pos_of_ne_zero z,rfl,rfl⟩

theorem continues (p q wish days r curve) :
    fee model (record p q none wish) ⟨0,1,2+days⟩ (.agreed r) curve=some (days*(400*r)) ∧
    fee model (record p q (some Amount.first) wish) ⟨0,1,2+days⟩ (.agreed r) curve=some 0 := by
  constructor
  · apply byCapital (record p q none wish) 400 days r curve rfl rfl rfl (by change (2:Nat)≠1;decide)
    intro i h
    rw [outstanding,(bothOrders p q wish i h).1]
    rfl
  · have t := byCapital (record p q (some Amount.first) wish) 0 days r curve rfl rfl rfl
      (by change (2:Nat)≠1;decide) (by
        intro i h
        rw [outstanding,(bothOrders p q wish i h).2]
        rfl)
    simpa using t

theorem difference :
    let f := afterJudgment none
    let credit := {f with c:={f.c with purpose:=.loan}}
    let charge := fun z => fee later z ⟨2,4,4⟩ (.agreed 1) line
    charge f=some 0 ∧ charge credit=some 800 ∧
    fee model credit ⟨0,1,4⟩ (.agreed 1) line=none ∧
    fee model (record .other .other none none) ⟨0,1,4⟩ (.agreed 1) line=some 800 ∧
    fee model (record .other .other none (some .capitalFirst)) ⟨0,1,4⟩ (.agreed 1) line=some 800 ∧
    fee model (record .other .other (some Amount.first) none) ⟨0,1,4⟩ (.agreed 1) line=some 0 := by
  repeat' first | apply And.intro | rfl
end Dogma.Interest.LoanExample
