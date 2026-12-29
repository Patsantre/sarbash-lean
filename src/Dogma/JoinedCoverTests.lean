import Dogma.JoinedCoverReport
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments.Backstop
open Cession Offset
open Dogma.Personal

namespace Tests


open Joined.Story (story free covered step setoff)
def fileAt (pos : Nat) : Events :=
  {story with
    cash:=⟨5,41,step 6,⟨11,1,3,.money 7,25⟩⟩
    other:={story.other with obligor:=3,amount:=35}
    letter:=setoff 35 (some (step pos))
    court:={story.court with filed:=step 14}
    closing:={story.closing with when:=step 13,known:=step 13}}
def single (pos : Nat) : Payments.File := ⟨fileAt pos,[]⟩
def extra (pos n : Nat) : Payments.File := ⟨fileAt pos,[Trial.extra 10 n]⟩
def before : Payments.File := ⟨{fileAt 9 with court:={(fileAt 9).court with filed:=step 12}},[]⟩
def ask (b : File) (n : Nat) := {b with original:={b.original with court:={b.original.court with amount:=n}}}
def timely (b : File) (n : Nat) :=
  ask {b with original:={b.original with court:={b.original.court with filed:=step 12}}} n
def clear (b : File) : Inquiry :=
  ⟨ticket b.original,.expiredWithoutPlea,.notExpired⟩

def read (b : File) (p : Plan) (i : Option Inquiry) :=
  (answer b i p).map fun z =>
    (z.history.written,z.face,z.atClose,z.history.preserved,z.broad,z.withinClaim,z.entireBalance)
def compare (b : File) (p : Plan) := read b p (some (clear b))

def small := ask before 32

theorem claimed :
    compare small free = some (40,some 40,some 40,32,40,some 32,some 40) ∧
    compare small covered = some (40,some 40,some 25,25,25,some 25,some 25) ∧
    compare (ask before 25) free = some (40,some 40,some 40,25,40,some 25,some 40) ∧
    compare (ask before 25) covered = some (40,some 40,some 25,25,25,some 25,some 25) ∧
    compare (single 9) free = some (40,some 40,some 40,0,0,some 0,some 0) ∧
    compare (single 9) covered = some (40,some 40,some 25,0,0,some 0,some 0) := by
  repeat' first | apply And.intro | rfl

theorem boundary :
    compare (timely (extra 9 14) 32) free = some (26,some 26,some 26,26,26,some 26,some 26) ∧
    compare (timely (extra 9 14) 32) covered = some (26,some 26,some 25,25,25,some 25,some 25) ∧
    compare (timely (extra 9 15) 32) free = some (25,some 25,some 25,25,25,some 25,some 25) ∧
    compare (timely (extra 9 15) 32) covered = some (25,some 25,some 25,25,25,some 25,some 25) ∧
    compare (timely (extra 9 40) 32) covered = some (0,some 0,some 0,0,0,some 0,some 0) := by
  repeat' first | apply And.intro | rfl

def over (b : File) : Option Inquiry := some {(clear b) with personal:=.expiryPleadedBySurety}
def principal (b : File) : Option Inquiry := some {(clear b) with borrowed:=.expiryPleadedBySurety}
def different (b : File) : Option Inquiry :=
  some {(clear b) with caseId:={(clear b).caseId with security:=55}}
def wrong (b : File) : Option Inquiry :=
  some {(clear b) with caseId:={(clear b).caseId with holder:=2}}

theorem pleas :
    read small free (over small) = some (40,some 40,some 40,32,40,some 0,some 0) ∧
    read small free (principal small) = some (40,some 40,some 40,32,40,some 0,some 0) ∧
    read small free (wrong small) = some (40,some 40,some 40,32,40,none,none) ∧
    read small covered (different small) = some (40,some 40,some 25,25,25,none,none) ∧
    read small covered none = some (40,some 40,some 25,25,25,none,none) ∧
    (study small none).inquiry = .missing ∧ (study small (wrong small)).inquiry = .unrelated := by
  repeat' first | apply And.intro | rfl

def exhausted := {before with original:={before.original with
    other:={before.original.other with amount:=60},letter:=setoff 60}}
def noLetter := {before with original:={before.original with letter:=setoff 35 none}}
def excluded := {before with original:={before.original with other:={before.original.other with noBar:=.no}}}
def possible := {before with original:={before.original with other:={before.original.other with noBar:=.unknown}}}
def otherPlan := {covered with noBar:=false}

theorem attempts :
    compare exhausted covered = some (15,some 15,some 0,0,0,some 0,some 0) ∧
    compare noLetter covered = some (75,some 60,some 60,60,60,some 60,some 60) ∧
    compare excluded covered = none ∧
    compare excluded otherPlan = some (75,some 60,some 60,60,60,some 60,some 60) ∧
    compare possible covered = some (40,some 40,some 25,25,25,some 25,some 25) ∧
    compare possible otherPlan = some (75,some 60,some 60,60,60,some 60,some 60) := by
  repeat' first | apply And.intro | rfl
end Tests

end Dogma.Joined.Payments.Backstop
