import Dogma.ConditionalExit
import Dogma.FaithRent





set_option autoImplicit false
namespace Dogma.Conditions.Vacate
open Unilateral

structure Demand where
  lessor : Person
  tenant : Person
  office : Key
  deriving DecidableEq,Repr

structure Agreement where
  use : Use
  office : Key

def permitted (a : Agreement) (r : Item Demand) (reasonable : Bool) (t : Moment) :=
  let q := a.use.q
  q.prior && q.c.first.commercialHere && q.c.second.commercialHere &&
  r.deal==q.c.deal && r.what.lessor==q.c.first.id && r.what.tenant==q.c.second.id &&
  r.what.office==a.office && r.time.through t &&
  (through a.use.notices t).all (fun e => e.uid != r.uid && e.time != r.time) &&
  ahead a.use reasonable r.time

theorem allowed (a r g t) : permitted a r g t=true ↔
    a.use.q.prior=true ∧ a.use.q.c.first.commercialHere=true ∧ a.use.q.c.second.commercialHere=true ∧
    r.deal=a.use.q.c.deal ∧ r.what.lessor=a.use.q.c.first.id ∧ r.what.tenant=a.use.q.c.second.id ∧
    r.what.office=a.office ∧ r.time.through t=true ∧
    (∀ e ∈ through a.use.notices t, e.uid≠r.uid ∧ e.time≠r.time) ∧
    g=true ∧ Trace.Admissible (through a.use.notices r.time) ∧
    a.use.q.act=.leave ∧ a.use.q.c.first.id≠a.use.q.c.second.id ∧ PowerAgreement a.use.q ∧
    ∃ e ∈ a.use.notices, e.deal=a.use.q.c.deal ∧ e.what=required a.use.q ∧
      a.use.since.through e.time=true ∧ e.time.earlier r.time=true ∧
      (matures e.time a.use.lag).through r.time=true := by
  simp [permitted,ahead_iff,List.all_eq_true,and_assoc]

theorem fitsExit (a r g t) (ok : permitted a r g t=true) :
    exercise .notAll a.use.q a.use.notices a.use.lag g r.time=true := by
  unfold permitted at ok
  exact uses _ _ _ (Bool.and_eq_true _ _ |>.mp ok).2

def office (n : Nat) : Agreement := ⟨⟨lease,⟨1,1⟩,n,[sent]⟩,81⟩
def letter (m : Moment) : Item Demand := ⟨10,7,m,⟨10,20,81⟩⟩
def check (n : Nat) (m : Moment) := permitted (office n) (letter m) true ⟨7,0⟩

theorem details :
    let r := letter ⟨7,0⟩
    check 0 ⟨5,1⟩=false ∧ check 0 ⟨5,2⟩=true ∧ check 2 ⟨6,9⟩=false ∧ check 2 ⟨7,0⟩=true ∧
    permitted (office 2) r false r.time=false ∧ permitted (office 2) r true ⟨6,9⟩=false ∧
    permitted (office 2) {r with what:=⟨10,21,81⟩} true r.time=false ∧
    permitted (office 2) {r with what:=⟨10,20,82⟩} true r.time=false ∧
    permitted (office 2) {r with deal:=8} true r.time=false ∧
    permitted (office 2) {r with uid:=9} true r.time=false ∧
    permitted {office 2 with use:={(office 2).use with since:=⟨5,2⟩}} r true r.time=false ∧
    permitted {office 2 with use:={(office 2).use with notices:=[]}} r true r.time=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Conditions.Vacate
