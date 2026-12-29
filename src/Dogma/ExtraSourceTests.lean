import Dogma.ExtraSourceLimits
import Dogma.MeansSeveralTests
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

namespace Dogma.Secondary.Means.Instant.Several.ExtraSource.Checks
open Instant.Test Several.Tests
open Dogma.Secondary.Trials (cut)

def third (n : Nat) (p : Evidence) : Bank :=
  let b := savings n cut p
  ⟨{b.order with account:=68},{b.funds with account:=68}⟩

def banks (x y z : Nat) (p := Evidence.unknown) (askFor := 1) : Input :=
  let a := item x noOther
  let b := savings y
  let c := third z p
  {file:=file a [.bank b,.bank c]
    [Several.Tests.separate "current" (.bank a.bank),Several.Tests.separate "savings" (.bank b),
     Several.Tests.separate "other" (.bank c),Several.Tests.separate "none" (.net a.facts)] (Presentation.send askFor)}

def triedBanks (x y z : Nat) (p := Evidence.unknown) (askFor := 100) : Input :=
  {banks x y z p askFor with failure:=some emptyFile}

def fullNet (p := Evidence.unknown) : Input :=
  {file:=debts {second with otherRight:=p} (item 0 facts)}

def snapshot (i : Input) :=
  (results .uncovered i).map fun r =>
    (r.cash,r.net,r.left,r.available,r.limits.block.lo,r.limits.block.hi)

def replies (i : Input) := (ask .uncovered i, ask .exhaust i, ask .complete i)

theorem before :
    examine .uncovered (banks 0 100 1).file=none ∧
    examine .uncovered fullNet.file=none ∧
    attempt .uncovered (triedBanks 0 0 0).file emptyFile=none ∧
    (∀ b : Bool, examine .uncovered (banks 0 100 1 (definite b)).file=some .no ∧
      examine .uncovered (fullNet (definite b)).file=some .no ∧
      tested (triedBanks 0 0 0 (definite b)).file=some (100,0,100)) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro b
  cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem liveOf {i : Input} {e : Evidence} (k : ask .uncovered i=some e)
    (a : Bool) (ok : e.allows a=true) : Live i := by
  apply (live_iff .uncovered i).mpr
  refine ⟨e,k,?_⟩
  rintro rfl
  cases ok

theorem full (v : Means.Reading) :
    Unique v (banks 0 100 1) 0 ∧ ask v (banks 0 100 1)=some .no ∧
    Unique v fullNet 0 ∧ ask v fullNet=some .no := by
  have l : Live (banks 0 100 1) := liveOf (e:=.no) rfl false rfl
  have m : Live fullNet := liveOf (e:=.no) rfl false rfl
  have b := fullBeforePayment l rfl (.bank (savings 100))
    (.tail _ (.tail _ (.head _))) rfl ((usable_iff ..).mpr (Nat.le_refl _)) v
  exact ⟨b.1,b.2,fullBeforePayment m rfl (.net facts) (.head _)
    ⟨rfl,rfl,rfl,rfl⟩ ((usable_iff ..).mpr (Nat.le_refl _)) v⟩

theorem empty (v : Means.Reading) :
    Unique v (triedBanks 0 0 0) 100 ∧ ask v (triedBanks 0 0 0)=some .yes := by
  have l : Live (triedBanks 0 0 0) := liveOf (e:=.yes) rfl true rfl
  have a : ∀ w ∈ (triedBanks 0 0 0).file.roster, Empty w := by
    intro w h
    change w ∈ [Way.net noOther,.bank (bank 0),.bank (savings 0),.bank (third 0 .unknown)] at h
    simp only [List.mem_cons] at h
    rcases h with rfl|rfl|rfl|rfl|k
    · rfl
    · rfl
    · rfl
    · rfl
    · cases k
  have u := emptyBeforePayment l rfl a 100 rfl v
  exact ⟨u,uniqueAnswer u⟩

theorem snapshots :
    snapshot (banks 0 100 1)=[(0,0,100,100,0,0),(0,0,100,100,0,0)] ∧
    snapshot fullNet=[(0,0,100,100,0,0),(0,0,100,100,0,0)] ∧
    snapshot (triedBanks 0 0 0)=[(0,0,100,0,100,100),(0,0,100,0,100,100)] ∧
    ask .uncovered (triedBanks 0 100 1)=some .no ∧
    ask .uncovered (banks 0 100 1 .conflict)=some .conflict ∧
    ask .uncovered (fullNet .conflict)=some .conflict ∧
    ask .uncovered (triedBanks 0 0 0 .conflict)=some .conflict := by
  repeat' first | apply And.intro | rfl

theorem changes :
    replies (banks 0 99 1)=(some .unknown,some .no,some .unknown) ∧
    replies (banks 0 99 1 .unknown 2)=(some .no,some .no,some .unknown) ∧
    snapshot (banks 0 99 1)=[(0,0,100,99,1,1),(0,0,100,100,0,0)] ∧
    possible .uncovered (banks 0 0 100) 0=some true ∧
    possible .uncovered (banks 0 0 100) 50=some false ∧
    possible .uncovered (banks 0 0 100) 100=some true ∧
    ask .uncovered (banks 0 0 100 .unknown 50)=some .unknown ∧
    possible .uncovered (banks 0 40 0) 60=some true ∧
    possible .exhaust (banks 0 40 0) 0=some true ∧
    possible .complete (banks 0 40 0) 100=some true := by
  repeat' first | apply And.intro | rfl

def partialCase : Input := {file:=partialPayment 31}

theorem stillOpen :
    Settled partialCase.file ∧ ask .uncovered partialCase=some .unknown ∧
    possible .uncovered partialCase 30=some true ∧
    possible .uncovered partialCase 45=some true ∧
    possible .uncovered partialCase 60=some true ∧
    possible .uncovered partialCase 61=some false := by
  have b : ∃ n s, Basis partialCase.file n s :=
    ((run_iff .uncovered partialCase.file
      ⟨30,0,70,60,⟨30,60⟩,0,⟨false,⟨30,60⟩⟩⟩).mp rfl).imp
        (fun _ k => k.imp fun _ h => h.1)
  obtain ⟨_,_,h⟩ := b
  exact ⟨ofBasis h,rfl,rfl,rfl,rfl,rfl⟩

def common (budget : Nat) : Input :=
  let f := (banks 0 36 64 .unknown 21).file
  {file:=replacePools f [
    ⟨"together",budget,[⟨"savings",.bank (savings 36)⟩,⟨"other",.bank (third 64 .unknown)⟩]⟩,
    Several.Tests.separate "current" (.bank f.docket.bank),
    Several.Tests.separate "none" (.net f.docket.facts)]}

theorem funds :
    snapshot (common 80)=[(0,0,100,36,64,64),(0,0,100,80,20,20)] ∧
    ask .uncovered (common 80)=some .unknown ∧
    possible .uncovered (common 80) 0=some false ∧
    (rows .uncovered (common 50)).map Prod.snd =
      [.found ⟨0,0,100,100,⟨100,100⟩,36,⟨false,⟨64,64⟩⟩⟩,.clash] ∧
    ask .uncovered (common 50)=some .yes ∧
    ask .uncovered (common 35)=some .conflict := by
  repeat' first | apply And.intro | rfl



def permitted (name : String) (b : Bank) (xs : Sheet) :=
  decide (Mark.mk ⟨name,100,⟨name,.bank b⟩⟩ (.bank (refineBank b true)) ∈ xs)

def oneOf (xs : Sheet) :=
  permitted "savings" (savings 40 cut .unknown) xs != permitted "other" (third 60 .unknown) xs

def linkedPair : Input :=
  let a := item 0 noOther
  let b := savings 40 cut .unknown
  let c := third 60 .unknown
  {file:=file a [.bank c,.bank b]
    [Several.Tests.separate "current" (.bank a.bank),Several.Tests.separate "savings" (.bank b),
     Several.Tests.separate "other" (.bank c),Several.Tests.separate "none" (.net a.facts)]
    (Presentation.send 50), together:=oneOf}

def misplaced : Input :=
  {linkedPair with together:=fun xs => permitted "other" (savings 40 cut .unknown) xs}

theorem tied :
    snapshot linkedPair=[(0,0,100,60,40,40),(0,0,100,40,60,60)] ∧
    ask .uncovered linkedPair=some .unknown ∧
    possible .uncovered linkedPair 0=some false ∧
    possible .uncovered linkedPair 100=some false ∧
    possible .uncovered {linkedPair with together:=fun _ => true} 0=some true ∧
    possible .uncovered {linkedPair with together:=fun _ => true} 100=some true ∧
    ask .uncovered misplaced=some .conflict := by
  repeat' first | apply And.intro | rfl

def document : Input :=
  {file:=debts {second with otherRight:=.unknown} (received [receipt]).docket}

def disputed : Input :=
  let d := {facts with otherRight:=.unknown}
  {file:=Several.Tests.pair {item 0 d with entries:=[paid true 30 14 ⟨6,4⟩]}}

theorem journal :
    snapshot document=[(0,0,100,43,57,57),(0,30,70,70,0,0)] ∧
    ask .uncovered document=some .unknown ∧
    possible .uncovered document 27=some false ∧
    (rows .uncovered disputed).map Prod.snd=
      [.gap,.found ⟨0,0,100,100,⟨100,100⟩,70,⟨false,⟨30,30⟩⟩⟩] ∧
    ask .uncovered disputed=none ∧ possible .uncovered disputed 30=none := by
  repeat' first | apply And.intro | rfl

def wrongFund : Input :=
  let b := savings 40 cut .unknown
  let m := Mark.mk ⟨"other",100,⟨"savings",.bank b⟩⟩ (.bank (refineBank b true))
  {linkedPair with together:=fun xs => decide (m ∈ xs)}

def wrongRoster : Input :=
  let f := (banks 0 100 1).file
  {file:={f with extra:=[.bank (savings 100),.bank (third 1 .yes)]}}

def unconfirmed : Input :=
  let f := (banks 0 100 1).file
  {file:={f with inventory:={f.inventory with compatible:=.unknown}}}

def problem : Failure :=
  {emptyFile with paper:={emptyFile.paper with reason:=.technical}}

theorem guards :
    ask .uncovered wrongFund=some .conflict ∧
    ask .uncovered wrongRoster=none ∧
    ask .uncovered unconfirmed=none ∧
    ask .uncovered {file:=twice}=none ∧
    ask .uncovered {file:=aliasAccount}=none ∧
    ask .uncovered {file:=accounts (savings 64 ⟨6,4⟩ .unknown)}=none ∧
    ask .uncovered {triedBanks 0 0 0 with failure:=some problem}=none ∧
    ask .uncovered {triedBanks 0 0 0 with
      failure:=some {emptyFile with title:="other"}}=none ∧
    ask .uncovered {triedBanks 0 0 0 with failure:=some (emptyFile cut)}=none ∧
    ask .uncovered (banks 0 0 0 .unknown 100)=some .yes := by
  repeat' first | apply And.intro | rfl

def bans : Input :=
  {file:=debts {second with
    ban:={second.ban with law:=.unknown,contract:=.unknown,scope:={above:=20}}}}

theorem restrictions :
    snapshot bans=[(0,0,100,100,0,0),(0,0,100,63,37,37),
      (0,0,100,43,57,57),(0,0,100,43,57,57)] ∧
    ask .uncovered bans=some .unknown ∧
    ask .uncovered {file:=debts {second with ban:={second.ban with law:=.conflict}}}=
      some .conflict ∧
    ask .uncovered {file:=Several.Tests.pair (item 0 {facts with right:=.unknown})}=none ∧
    ask .uncovered {file:=Several.Tests.pair (item 0 {facts with otherRight:=.unknown})}=
      some .unknown := by
  repeat' first | apply And.intro | rfl



theorem refuteInterval :
    ¬ (∀ i : Input, Live i → ∀ a b z, possible .uncovered i a=some true →
      possible .uncovered i b=some true → a ≤ z → z ≤ b →
      possible .uncovered i z=some true) := by
  intro claim
  have l : Live linkedPair := liveOf (e:=.unknown) rfl true rfl
  have h := claim linkedPair l 40 60 50 rfl rfl (by decide) (by decide)
  have k : possible .uncovered linkedPair 50=some false := rfl
  rw [k] at h
  cases h



theorem noSplice :
    ¬∃ r ∈ results .uncovered document, r.net=30 ∧ r.available=43 := by
  have k : results .uncovered document=
      [⟨0,0,100,100,⟨100,100⟩,43,⟨false,⟨57,57⟩⟩⟩,
       ⟨0,30,70,100,⟨70,70⟩,70,⟨false,⟨0,0⟩⟩⟩] := rfl
  rw [k]
  rintro ⟨r,m,a,b⟩
  simp only [List.mem_cons] at m
  rcases m with rfl|rfl|k <;> contradiction

end Dogma.Secondary.Means.Instant.Several.ExtraSource.Checks
