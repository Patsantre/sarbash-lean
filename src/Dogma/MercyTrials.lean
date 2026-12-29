import Dogma.MercyLedger
set_option autoImplicit false
namespace Dogma.Mercy.Notice

def revised (v : Window) (s : Assessment) (h : History) (c k : Moment)
    (xs : List (Item Forgiveness.Rejection)) :=
  if issue v s h.facts c h.through=some h.prior then update v s h c k xs else none

theorem recheck (v s h c k xs z) :
    revised v s h c k xs=some z ↔ issue v s h.facts c h.through=some h.prior ∧
      h.through.through k=true ∧
      issue v s {h.facts with notice:={h.facts.notice with mailed:=h.facts.notice.mailed ++ xs}} c k=some z := by
  unfold revised
  split
  · rename_i w
    cases t : h.through.through k <;> simp [w,update,t]
  · rename_i w;simp [w]

namespace Tests
open Forgiveness
def stamp (n : Nat) : Moment := ⟨n,24⟩
def b := Mercy.Trials.loan
def f : File := ⟨⟨4,17,⟨0,2⟩,⟨7,3,2,false⟩⟩,some ⟨1,1⟩,stamp 3,[]⟩
def dispatch : Mailing := ⟨⟨51,17,⟨2,4⟩,⟨4,2,3⟩⟩,some ⟨4,0⟩⟩
def money (t : Moment) : Item Delivery := ⟨12,17,t,⟨7,2,3,.money 1,70⟩⟩
def a : Case := ⟨b,f,60,[money ⟨1,3⟩]⟩
def closeAt (s : Assessment) (d : Nat) := issue .throughEnd s a (stamp 1) (stamp d)
def history : History := ⟨a,stamp 1,(.pending ⟨1,1⟩,⟨60,40,0,30⟩)⟩
def objection (h : History) := revised .throughEnd .provisional h (stamp 1) (stamp 4) [dispatch.sent]

theorem interimPayment :
    closeAt .provisional 1=some history.prior ∧
    closeAt .final 1=some (.pending ⟨1,1⟩,⟨0,70,30,0⟩) ∧
    closeAt .final 4=some (.discharged ⟨1,1⟩,⟨60,40,0,30⟩) ∧
    objection history=some (.objected,⟨0,70,30,0⟩) ∧
    objection {history with prior:=(.pending ⟨1,1⟩,⟨60,70,0,0⟩)}=none ∧
    issue .throughEnd .final {a with paid:=[money ⟨1,0⟩]} (stamp 1) (stamp 4)=
      some (.discharged ⟨1,1⟩,⟨30,70,0,0⟩) ∧
    issue .throughEnd .final {a with paid:=[money ⟨1,1⟩]} (stamp 1) (stamp 4)=none ∧
    issue .throughEnd .final {a with paid:=a.paid++a.paid} (stamp 1) (stamp 4)=none := by
  repeat' first | apply And.intro | rfl

theorem reply3741 :
    readAt .atBoundary b (report f false [dispatch]) (stamp 4)=some .objected ∧
    readAt .atBoundary b (report f true [dispatch]) (stamp 4)=some (.discharged ⟨1,1⟩) ∧
    readAt .atBoundary b f (stamp 3)=some (.pending ⟨1,1⟩) ∧
    readAt .throughEnd b f (stamp 3)=some (.discharged ⟨1,1⟩) ∧
    readAt .throughEnd b {f with mailed:=[{dispatch.sent with time:=stamp 3}]} (stamp 3)=some .objected ∧
    readAt .throughEnd b {f with mailed:=[{dispatch.sent with time:=⟨3,25⟩}]} (stamp 4)=
      some (.discharged ⟨1,1⟩) ∧
    readAt .throughEnd b {f with mailed:=[{dispatch.sent with what:=⟨5,2,3⟩}]} (stamp 4)=
      some (.discharged ⟨1,1⟩) ∧
    readAt .throughEnd b {f with delivery:=none} (stamp 4)=some .unreceived := by
  repeat' first | apply And.intro | rfl

def receipt (e : Evidence) :=
  Evidence.conclude (e.options.map (fun arrived =>
    readAt .throughEnd b {f with delivery:=if arrived then f.delivery else none} (stamp 4)))
      (· == some (.discharged ⟨1,1⟩))

theorem distinction : receipt .unknown=.unknown ∧ receipt .no=.no ∧
    receipt .yes=.yes ∧ receipt .conflict=.conflict := by
  repeat' first | apply And.intro | rfl
theorem notAll :
    finalBalance .throughEnd {a with paid:=[]} (stamp 1) (stamp 4)=
      some (.discharged ⟨1,1⟩,60,40,0) ∧
    finalBalance .throughEnd a (stamp 1) (stamp 4)=
      some (.discharged ⟨1,1⟩,60,0,30) ∧
    finalBalance .throughEnd {a with paid:=[money ⟨1,0⟩]} (stamp 1) (stamp 4)=
      some (.discharged ⟨1,1⟩,30,0,0) ∧
    finalBalance .throughEnd a ⟨1,0⟩ (stamp 4)=
      some (.discharged ⟨1,1⟩,0,100,0) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Mercy.Notice
