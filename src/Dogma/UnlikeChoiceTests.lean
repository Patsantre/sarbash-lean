import Dogma.UnlikeChoiceLegacy
import Dogma.ElectionAgreementTests



set_option autoImplicit false
namespace Dogma.UnlikeChoice.Tests
open Alternative MixedElection MixedElection.History
open MixedElection.History.Both.Examples

def silence : Act := ⟨.abstain,.information 7,1⟩
def prohibition : Bond := ⟨41,102,41,.agreement,11,31,.abstain,.information 7,1⟩
def menuOf (h : History) (acts : List Act) :=
  {h with f := {h.f with c := {h.old with acts := acts}}}
def story (i : Nat) (xs : List Event) (notice := 2) :=
  menuOf (book i xs notice) [silence,cash]
def mixed := story 3 [confirm]
def before := story 2 []
def ban := say 3 11 31 silence
def firstBan := say 1 11 21 silence
def earlier := story 3 [firstBan,confirm]
def fixedBan (x : Event) (s : Moment) := Finding.bound x dp s (some prohibition)
def both (z : Finding) : List (Both.Order × Finding) :=
  [(.speechFirst,z),(.transferFirst,z)]

theorem originalFailure (n : Nat) :
    full mixed.f = true ∧ mixed.gate = .invalid ∧ Both.pairs mixed = [] ∧
    Both.common mixed = none ∧ Transfer.review mixed.v (file mixed.f n) mixed.t mixed.xs = none ∧
    Both.common (menuOf mixed [{silence with mode := .doAct},cash]) = some cashClaim ∧
    Alternative.result mixed.v mixed.now mixed.t mixed.xs = some (.claim owedCash) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  apply impossible mixed n ((clear_iff mixed).mp rfl) _ _ (mixed.unchosen.mp rfl)
    silence cash (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) (by decide)
  · intro x m
    have e : x = confirm := by simpa [mixed,story,menuOf,book] using m
    subst x
    exact fun _ _ => by decide
  · intro x m
    have e : x = confirm := by simpa [mixed,story,menuOf,book] using m
    subst x
    rw [←former_iff]; decide

theorem transition :
    pairs before = both (.openChoice dp) ∧
    inspect before .speechFirst silence = some (.openChoice dp,parcel before silence) ∧
    inspect before .speechFirst cash = some (.openChoice dp,parcel before cash) ∧
    (parcel before silence).acquired.b = prohibition ∧
    (parcel before cash).acquired.b = owedCash ∧
    pairs mixed = both (bound confirm) ∧ common mixed = some cashClaim ∧
    inspect mixed .speechFirst cash = some (bound confirm,parcel mixed cash) ∧
    inspect mixed .transferFirst silence = none ∧
    pairs (story 3 [ban]) = both (fixedBan ban (t 3)) ∧
    inspect (story 3 [ban]) .transferFirst cash = none ∧
    pairs earlier = both (fixedBan firstBan (t 2)) ∧
    Transfer.review earlier.v (file earlier.f 1) earlier.t earlier.xs =
      some (.afterTransfer (.claim prohibition)) ∧
    Transfer.review earlier.v (file earlier.f 100) earlier.t earlier.xs = none := by
  repeat' first | apply And.intro | rfl

theorem witnesses (o : Both.Order) :
    Ready before ∧ Both.Free before o ∧ Authority before.v before.now before.t dp ∧
    Ready mixed ∧ Selected mixed o confirm dp (t 3) ∧
    Ready earlier ∧ Selected earlier o firstBan dp (t 2) := by
  have b := (open_iff before o silence dp (parcel before silence)).mp (by cases o <;> rfl)
  have m := (bound_iff mixed o confirm dp (t 3) owedCash).mp ((member ..).mpr (by cases o <;> rfl))
  have e := (bound_iff earlier o firstBan dp (t 2) prohibition).mp
    ((member ..).mpr (by cases o <;> rfl))
  exact ⟨b.1,b.2.1,b.2.2.1,m.1,m.2.1,e.1,e.2.1⟩



def fork := story 3 [retry,ban]
def agree := story 3 [retry,confirm]
theorem orders :
    pairs (story 2 [retry]) = [(.speechFirst,.openChoice dp),(.transferFirst,bound retry)] ∧
    pairs fork = [(.speechFirst,fixedBan ban (t 3)),(.transferFirst,bound retry)] ∧
    common fork = none ∧
    inspect fork .speechFirst cash = none ∧ inspect fork .transferFirst silence = none ∧
    pairs agree = [(.speechFirst,bound confirm),(.transferFirst,bound retry)] ∧
    common agree = some cashClaim ∧
    pairs (story 3 [firstBan,retry,confirm]) = both (fixedBan firstBan (t 2)) := by
  repeat' first | apply And.intro | rfl

theorem spliceImpossible :
    (Both.Order.speechFirst,bound retry) ∉ pairs agree ∧
    (Both.Order.transferFirst,bound confirm) ∉ pairs agree ∧
    (Both.Order.speechFirst,Finding.bound confirm dp (t 2) (some owedCash)) ∉ pairs agree ∧
    (Both.Order.transferFirst,Finding.bound retry dp (t 2) (some prohibition)) ∉ pairs fork := by
  simp only [member]
  decide

def wrong := say 3 11 31 {cash with units := 99}
def bystander : Event := ⟨602,102,t 2,⟨41,77,cash,.oral 11 true⟩⟩
def delegate (h : History) (toWhom : To) :=
  {h with f := {h.f with c := {h.old with grantTo := some ⟨.contract,toWhom⟩}}}

theorem ineffective :
    pairs (story 3 [wrong]) = both (.openChoice dp) ∧
    pairs (story 3 [say 3 11 21]) = both (.openChoice dp) ∧
    pairs (story 3 [say 3 11 31 {silence with mode := .doAct}]) = both (.openChoice dp) ∧
    pairs (story 3 [{confirm with deal := 103}]) = both (.openChoice dp) ∧
    pairs (story 3 [{confirm with what := {confirm.what with debt := 42}}]) = both (.openChoice dp) ∧
    pairs (story 3 [say 1 11 21 {cash with units := 99},confirm]) = both (bound confirm) ∧
    pairs (story 3 [bystander]) = both (.openChoice dp) ∧
    pairs (story 3 [bystander,confirm]) = both (bound confirm) ∧
    common (delegate (story 3 [bystander]) (.outsider 77)) = some cashClaim ∧
    pairs (story 4 [wrong]) = both (.openChoice cp) ∧
    common (story 4 [say 4 31 11 cash]) = some cashClaim ∧
    pairs (story 4 [say 4 21 11 cash]) = both (.openChoice cp) := by
  repeat' first | apply And.intro | rfl

def oldSays := say 2 21 11 cash
def newSays := say 3 31 11 cash
def credit := Grant.mk .contract .creditor
def granted := delegate (story 3 [oldSays,newSays]) .creditor
def oldP : Power := ⟨21,.granted credit⟩
def newP : Power := ⟨31,.granted credit⟩

theorem powers :
    common granted = some cashClaim ∧
    pairs granted = [(.speechFirst,.bound oldSays oldP (t 2) (some owedCash)),
      (.transferFirst,.bound newSays newP (t 3) (some owedCash))] ∧
    pairs (delegate mixed .creditor) = both (.openChoice newP) ∧
    pairs (delegate (story 4 [say 4 11 31]) .creditor) =
      both (.openChoice ⟨11,.returned credit⟩) ∧
    common {delegate (story 4 [say 4 11 31]) .creditor with v := {after := .expression}} =
      some cashClaim := by
  repeat' first | apply And.intro | rfl



def letter (sent arrived : Nat) : Event :=
  ⟨808,102,t 0,⟨41,11,cash,.written ⟨31,false,t sent,some (t arrived)⟩⟩⟩
def oppose := say 5 31 11 silence
def raw := [letter 3 4,oppose]
def byClock (c : Counting) :=
  {story 5 (Clock.timeline c (t 5) raw) with v := {count := c}}

theorem clocks :
    (byClock .sent).xs = [{letter 3 4 with time := t 3},oppose] ∧
    (byClock .reached).xs = [{letter 3 4 with time := t 4},oppose] ∧
    pairs (byClock .sent) = both (bound {letter 3 4 with time := t 3}) ∧
    pairs (byClock .reached) = both (.bound oppose cp (t 5) (some prohibition)) ∧
    failures {byClock .sent with v := {count := .reached}} = [.entries] ∧
    pairs {mixed with v := {count := .sent}} = pairs mixed ∧
    pairs {mixed with v := {count := .reached}} = pairs mixed := by
  repeat' first | apply And.intro | rfl

def paid := give 4 31 cash 100
def former := give 4 21 cash 100
theorem settlement :
    pairs (story 4 [confirm,paid]) = both (.bound confirm dp (t 3) none) ∧
    inspect (story 4 [confirm,paid]) .speechFirst cash = none ∧
    pairs (story 4 [ban,paid]) = both (fixedBan ban (t 3)) ∧
    pairs (story 4 [confirm,give 4 31 cash 99]) = both (bound confirm) ∧
    common (story 4 [confirm,former] 3) = some cashClaim ∧
    common (story 4 [confirm,former] 5) = some (.afterTransfer .discharged) ∧
    pairs (story 3 [give 1 21 cash 100,ban]) = both (.satisfiedBefore (give 1 21 cash 100) dp) ∧
    pairs (story 3 [give 3 31 cash 100]) = both (.bound (give 3 31 cash 100) dp (t 3) none) := by
  repeat' first | apply And.intro | rfl

theorem refused :
    failures {mixed with f := {mixed.f with permitted := false}} = [.title] ∧
    failures {mixed with f := {mixed.f with willTake := false}} = [.title] ∧
    failures {mixed with f := {mixed.f with willGive := false}} = [.title] ∧
    failures {mixed with f := {mixed.f with toParty := 77}} = [.title] ∧
    failures {mixed with f := {mixed.f with m := {mixed.m with key := 42}}} = [.title] ∧
    failures (story 3 [{confirm with uid := 500}]) = [.entries] ∧
    failures (story 3 [retry,{confirm with uid := retry.uid}]) = [.order] ∧
    failures (story 3 [confirm,retry]) = [.order] ∧
    failures (story 2 [confirm]) = [.entries] ∧
    failures (story 1 []) = [.period] ∧
    failures (story 3 [give 2 31 cash 100]) = [.coincidence] ∧
    failures (story 3 [{letter 1 3 with time := t 3}]) = [.crossing] ∧
    failures (story 4 [confirm,former] 4) = [.receipt] ∧
    failures (menuOf mixed [silence,{cash with units := 0}]) = [.original,.successor] ∧
    failures (menuOf mixed [cash,cash]) = [.original,.successor] ∧
    failures (delegate mixed (.outsider 31)) = [.successor] ∧
    pairs (story 3 [give 2 31 cash 100]) = [] ∧ failures fork = [] := by
  repeat' first | apply And.intro | rfl



def disclose : Act := {silence with mode := .doAct}
def tell := say 2 11 31 disclose
def twins := menuOf (story 3 [tell,ban]) [disclose,silence]
def positive : Bond := {prohibition with conduct := .doAct}
theorem attack :
    positive.units = prohibition.units ∧ positive.object = prohibition.object ∧
    pairs twins = [(.speechFirst,fixedBan ban (t 3)),(.transferFirst,.bound tell dp (t 2) (some positive))] ∧
    common twins = none ∧
    inspect twins .speechFirst disclose = none ∧ inspect twins .transferFirst silence = none ∧
    Alternative.result earlier.v earlier.now earlier.t earlier.xs = some (.claim owedCash) ∧
    common earlier = some (.afterTransfer (.claim prohibition)) ∧
    common (menuOf mixed [{silence with units := 37},cash]) = some cashClaim ∧
    common (menuOf mixed [cash,silence]) = some cashClaim ∧
    common (menuOf mixed [silence,job,cash]) = some cashClaim := by
  repeat' first | apply And.intro | rfl

def outsider : Event := ⟨603,102,t 3,⟨41,77,cash,.oral 11 true⟩⟩



theorem oneStep (o : Both.Order) :
    advance before confirm = mixed ∧
    run (advance before confirm) o = some (bound confirm) ∧
    run (advance before wrong) o = some (.openChoice dp) ∧
    run (advance before outsider) o = some (.openChoice dp) := by
  obtain ⟨g,v,_,ok,_⟩ := witnesses o
  have good : Oral before confirm 31 false :=
    ⟨rfl,rfl,rfl,List.Mem.tail _ (List.Mem.head _),Or.inl rfl,Or.inl ⟨rfl,rfl⟩⟩
  have amount : ¬Oral before wrong 31 false :=
    fun q => (by decide : wrong.what.act ∉ before.old.acts) q.2.2.2.1
  have person : ¬Oral before outsider 11 true :=
    fun q => (by decide : (77 : Person) ≠ 11) q.2.2.1
  exact ⟨rfl,
    (step_iff before o confirm 31 false _ g v rfl rfl).mpr ⟨ok,.inl ⟨good,rfl⟩⟩,
    (step_iff before o wrong 31 false _ g v rfl rfl).mpr
      ⟨(clear_iff _).mp rfl,.inr ⟨amount,rfl⟩⟩,
    (step_iff before o outsider 11 true _ g v rfl rfl).mpr
      ⟨(clear_iff _).mp rfl,.inr ⟨person,rfl⟩⟩⟩

theorem irrevocable (o : Both.Order) :
    Both.Fixed (advance mixed paid) o confirm ∧
    Both.who (advance mixed paid) o confirm = dp ∧
    (advance mixed paid).start confirm = t 3 := by
  obtain ⟨_,_,_,g,c,_⟩ := witnesses o
  have keep := locked mixed o paid confirm g rfl ((clear_iff _).mp rfl) c.1
  exact ⟨keep.1,keep.2.1.trans ((authority mixed o confirm dp g).mpr c.2.1),keep.2.2.trans rfl⟩



theorem incompatible :
    inspect fork .speechFirst silence = some (fixedBan ban (t 3),parcel fork silence) ∧
    inspect fork .transferFirst cash = some (bound retry,parcel fork cash) ∧
    ¬∃ o z w r s, inspect fork o silence = some (z,r) ∧ inspect fork o cash = some (w,s) := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨o,z,w,r,s,bothOut⟩
  have free := ((together_iff fork o silence cash z w r s (by decide)).mp bothOut).2.1
  have no := (Both.vacant ..).mpr free
  cases o <;> exact (by decide : Both.pick fork _ ≠ none) no

end Dogma.UnlikeChoice.Tests
