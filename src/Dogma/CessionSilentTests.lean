import Dogma.CessionSilent
set_option autoImplicit false
namespace Dogma.Cession.Silent.Period
open Cession.Trials Bundle Bundle.Trials






def request (t : Moment) : Sole.Reference :=
  ⟨17,3,6,true,true,t,51,none⟩
def links (n : Nat) (t : Moment) (hold : Bool) :=
  let late := (claim n).terms.due.earlier t
  let fee := {credit with amount:=some (n/10),since:=⟨18,1⟩}
  let sure := {if hold then kept else guarantee with amount:=if late then some n else none}
  [fee,sure] ++ (if late then [{accrued with since:=⟨20,2⟩}] else [])

def data (n : Nat) (t : Moment) (v : Reading) (hold : Bool) (full := true) :=
  if (Moment.mk 18 1).through t && n%10==0 then
    assign (request t) full true [claim n] v (links n t hold)
  else none

def showAt (paid : Nat) (t : Moment) (v := Reading.together) (hold := false) (full := true) :=
  (data (100-paid) t v hold full).map fun z =>
    (z.1.b.units,z.2.map fun a => (a.term.key,a.amount))

theorem responsible (n t h) :
    (links n t h).map (fun a => (a.term.key,a.amount))=
      if (claim n).terms.due.earlier t then
        [(11,some (n/10)),(12,some n),(13,some 4)]
      else [(11,some (n/10)),(12,none)] := by
  cases d : (claim n).terms.due.earlier t <;> cases h <;>
    simp [links,d,credit,guarantee,kept,accrued]

theorem replacement (n t v h b ys) (ok : data n t v h=some (b,ys)) :
    b.b={(claim n).b with creditor:=6} ∧ b.terms.due=⟨20,1⟩ ∧
     ∀ y, y ∈ ys ↔ ∃ a ∈ links n t h, Attached (Sole.transfer (request t) (claim n)).move a ∧
        Default v a.term ∧ {a with holder:=6}=y := by
  unfold data at ok
  split at ok
  · obtain ⟨r,e,g⟩ := principal _ _ _ _ _ _ _ _ ok
    change [claim n]=[r] at e
    cases e
    exact g
  · contradiction

theorem samples :
    showAt 0 ⟨20,1⟩=some (100,[(11,some 10),(12,none)]) ∧
    showAt 40 ⟨20,1⟩=some (60,[(11,some 6),(12,none)]) ∧
    showAt 40 ⟨20,2⟩=some (60,[(11,some 6),(12,some 60),(13,some 4)]) ∧
    showAt 40 ⟨20,2⟩ .enumerate=some (60,[]) ∧
    showAt 40 ⟨20,2⟩ .together true=some (60,[(11,some 6),(13,some 4)]) ∧
    showAt 40 ⟨20,2⟩ .together false false=none ∧
    showAt 40 ⟨18,0⟩=none ∧ showAt 41 ⟨20,2⟩=none ∧ showAt 100 ⟨20,2⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Silent.Period
