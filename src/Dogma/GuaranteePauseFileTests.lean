import Dogma.GuaranteePauseFile
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
namespace Dogma.Guarantee.Pause.Docket.Example
open Guarantee.Call (amended prescribed act explanation sheet)

def see (a : Topic) (positive := false) : Indication :=
  ⟨5,8,a,positive,⟨11,2⟩,some true,some false⟩
def document := see (.annex 0 act)
def event := see (.event 14)
def basisOfDebt := see (.debt 11 2)
def accepted := see (.performance 11 2 1 true) true
def sample (s : Indication) : Case :=
  ⟨bank,prescribed,100,amended,[],[],⟨11,3⟩,7,none,[s]⟩
def status (i : Indication) := assess (sample i)
theorem papers :
    status document=some (.yes,100) ∧
    status (see (.annex 1 act))=some (.no,100) ∧
    status (see (.annex 1 explanation))=some (.yes,100) ∧
    status (see (.annex 2 explanation))=some (.no,100) ∧
    status (see (.demand (Review.Principal.body amended)))=some (.yes,100) ∧
    status (see (.demand (Review.Principal.body {amended with requested:=99})))=some (.no,100) ∧
    status {document with positive:=true}=some (.no,100) ∧
    status {document with confirmed:=some true}=some (.yes,100) ∧
    status {document with doc:=7}=some (.no,100) ∧
    status {document with request:=9}=some (.no,100) := by
  repeat' first | apply And.intro | rfl

theorem grounds :
    status event=some (.yes,100) ∧ status (see (.event 13))=some (.no,100) ∧
    status {event with positive:=true}=some (.no,100) ∧
    status basisOfDebt=some (.yes,100) ∧ status (see (.debt 11 4))=some (.no,100) ∧
    status (see (.debt 12 2))=some (.no,100) ∧
    status {basisOfDebt with positive:=true}=some (.no,100) ∧
    status accepted=some (.yes,100) ∧
    status (see (.performance 11 2 1 false) true)=some (.no,100) ∧
    status (see (.performance 11 2 4 true) true)=some (.no,100) ∧
    status {accepted with positive:=false}=some (.no,100) := by
  repeat' first | apply And.intro | rfl

def x := sample document
def transfer (n pos : Nat) := Ledger.money 1 11 pos 8 n
theorem paid :
    assess {x with paid:=[transfer 40 2]}=some (.yes,60) ∧
    assess {x with paid:=[transfer 100 2]}=none ∧
    assess {x with paid:=[transfer 40 3]}=none ∧
    assess {x with paid:=[transfer 100 4]}=some (.yes,100) ∧
    assess {x with paid:=[transfer 40 2,transfer 40 2]}=none ∧
    assess {x with paid:=[{transfer 40 2 with what:={(transfer 40 2).what with received:=false}}]}=
      some (.yes,100) ∧
    assess {x with f:={amended with main:={amended.main with channel:=.hand}}}=none ∧
    assess {x with f:={amended with main:={amended.main with fromParty:=2}}}=none := by
  repeat' first | apply And.intro | rfl

def later (at_ : Moment) (link := some true) :=
  let p := {Call.extra with accompaniesRequest:=link}
  {x with f:={amended with additions:=[p]},start:=at_,signs:=[see (.supplement 0 0 explanation)]}
theorem extra :
    granted .enumerated .now (suspension (later ⟨14,0⟩))=false ∧
    granted .enumerated .now (suspension (later ⟨14,1⟩))=false ∧
    granted .enumerated .now (suspension (later ⟨14,2⟩))=true ∧
    granted .enumerated .now (suspension (later ⟨14,2⟩ (some false)))=false ∧
    assess (later ⟨14,2⟩)=none := by
  repeat' first | apply And.intro | rfl

theorem dates :
    status {event with reasonable:=none}=some (.unknown,100) ∧
    status {event with reasonable:=some false}=some (.no,100) ∧
    status {event with known:=⟨11,4⟩}=some (.no,100) ∧
    status {event with known:=⟨11,3⟩}=some (.yes,100) ∧
    assess {x with duration:=8}=none ∧ assess {x with duration:=0}=none ∧
    assess {x with start:=⟨11,1⟩}=none ∧
    assess {x with release:=some ⟨11,3⟩}=none ∧
    periodOpen x ⟨11,2⟩=false ∧ periodOpen x ⟨11,3⟩=true ∧
    periodOpen x ⟨18,4⟩=true ∧ periodOpen x ⟨19,0⟩=false ∧
    periodOpen {x with release:=some ⟨15,2⟩} ⟨15,2⟩=false := by
  repeat' first | apply And.intro | rfl

def asAsset (a : Asset) := {x with g:={x.g with object:=a},f:={amended with subject:=a}}
def notYet := {x with f:={amended with main:={amended.main with delivery:=.received ⟨11,4⟩}},signs:=[event]}
def assetPaid (a : Asset) :=
  let e := transfer 40 2
  {x with paid:=[{e with what:={e.what with asset:=a}}]}
theorem currency :
    assess (asAsset (.money 1))=some (.yes,100) ∧
    assess (asAsset (.shares 1))=none ∧ assess (asAsset (.bonds 1))=none ∧
    (account (asAsset (.shares 1))).isSome=true ∧
    periodOpen (asAsset (.shares 1)) ⟨11,3⟩=false ∧
    granted .enumerated .now (suspension notYet)=true ∧ assess notYet=none ∧
    assess (assetPaid (.money 1))=some (.yes,60) ∧
    assess (assetPaid (.money 2))=some (.yes,100) ∧
    assess (assetPaid (.shares 1))=some (.yes,100) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Pause.Docket.Example
