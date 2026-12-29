import Dogma.GuaranteeCostAudit
import Dogma.GuaranteeCostTests
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

namespace Dogma.Guarantee.Cost.Audit
open Guarantee.End.Accord (Case text page paid money)
open Guarantee.Review (Appearance cleared)
open Guarantee.Ledger (Payment allowed)

theorem dateBound (x ds p c n d) (yes : recover .demand x ds p c=some n)
    (e : Item Payment) (m : e ∈ money x) (a : allowed (text x) x.cut e=true)
    (early : x.dispatch.since=some d) (f : Call.Request) (mem : f ∈ x.requests)
    (key : f.main.demand=e.what.call) (k : Key) (need : k ∈ x.dispatch.filing.required.map (·.kind)) :
    d ≤ f.main.sent.day := by
  obtain ⟨r,_,_,onlyOne,u,_,_,ok⟩ := documents _ _ _ _ _ _ yes e m a
  have eq := onlyOne f mem key
  subst r
  obtain ⟨_,_,_,_,_,_,_,_,_,marked⟩ := (Review.Numbered.inspect_iff ..).mp ((examined_iff ..).mp ok).1
  obtain ⟨_,_,_,_,_,_,_,_,hi,lo⟩ := Review.Numbered.individual _ _ _ _ (marked k need) 0
    (marked k need).1
  exact Nat.le_trans (lo d early) hi

namespace Tests
open Cost.Trials (book usual e coveredByBank)
def stamp (call day : Nat) : Appearance := {Review.old with demand:=call,dated:=day}
def note (call day : Nat) : Appearance := {stamp call day with exhibit:=8}
def later (d : Nat) : Case :=
  let a := {book with dispatch:={book.dispatch with since:=some d},history:=[e]}
  {a with marks:=[⟨page a,3,.law,true⟩]}
def both : Case := {book with
  requests:=[Call.amended,{Call.amended with main:={Call.amended.main with demand:=17}}]
  history:=[e,Ledger.money 2 12 2 17 31]}
def answer (x : Case) (ds : List Appearance) (p := usual) :=
  (paid x,confirmed .demand x ds true,confirmed .demand x ds false,recover .demand x ds p 1)

theorem calendar :
    claim (later 13) usual 1=some 50 ∧
    answer (later 13) [stamp 8 13,note 8 13]=(50,0,50,none) ∧
    answer (later 13) [stamp 8 9,note 8 9]=(50,0,50,none) ∧
    answer (later 9) [stamp 8 9,note 8 9]=(50,50,0,some 50) ∧
    answer (later 9) [stamp 8 8,note 8 9]=(50,0,50,none) ∧
    answer (later 9) [stamp 8 10,note 8 9]=(50,0,50,none) ∧
    answer (later 9) [stamp 8 9,stamp 8 9,note 8 9]=(50,0,50,none) ∧
    answer {later 9 with marks:=(later 13).marks} [stamp 8 9,note 8 9]=(50,50,0,none) := by
  repeat' first | apply And.intro | rfl

theorem tooLate (ds p c n) : recover .demand (later 13) ds p c ≠ some n := by
  intro h
  have bad : 13 ≤ 9 := dateBound _ _ _ _ _ _ h e (List.mem_cons_self ..) rfl rfl
    Call.amended (List.mem_cons_self ..) rfl 7 (List.mem_cons_self ..)
  omega

theorem several :
    answer both []=(81,0,81,none) ∧
    answer both [stamp 8 9,note 8 9]=(81,50,31,none) ∧
    answer both [stamp 17 9,note 17 9]=(81,31,50,none) ∧
    answer both [stamp 8 9,note 8 9,stamp 17 9,note 17 9]=(81,81,0,some 81) ∧
    answer both [stamp 8 9,note 8 9,stamp 17 9,note 17 9] coveredByBank=(81,81,0,some 0) ∧
    answer both [stamp 8 9,note 8 9,{stamp 17 9 with contents:=false},note 17 9]=(81,50,31,none) ∧
    answer {both with cut:=⟨12,1⟩} [stamp 8 9,note 8 9]=(50,50,0,some 50) ∧
    recover .issued both [stamp 8 9,note 8 9,stamp 17 9,note 17 9] usual 1=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Guarantee.Cost.Audit
