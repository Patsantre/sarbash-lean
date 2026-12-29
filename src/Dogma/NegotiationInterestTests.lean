import Dogma.NegotiationInterestArgument

set_option autoImplicit false
namespace Dogma.Faith.Negotiations.PriceUse.Tests
open SignatureUse (Realized Signed)
open Interest (Admissible Entered)



def offer : Act := ⟨101,96,⟨1,1⟩,⟨11,22,.text 7⟩⟩
def sign : Act := ⟨102,96,⟨2,1⟩,⟨22,11,.signature 7⟩⟩
def closing : Act := ⟨103,96,⟨2,3⟩,⟨11,22,.contract⟩⟩
def pact : Interest.Agreement := ⟨closing,7,101,102⟩
def citation : Interest.Use := ⟨⟨104,96,⟨3,1⟩,⟨7,101,11,22⟩⟩,103,.unknown⟩
def money : Item Delivery := ⟨105,96,⟨3,2⟩,⟨101,22,33,.money 1,120⟩⟩

def papers (h : Evidence) : Interest.File :=
  ⟨⟨96,11,22,.obligation⟩,⟨3,2⟩,[offer,sign,closing],offer,⟨101,7,true,h⟩,some pact,
    some citation⟩

def via33 : Input :=
  ⟨papers .yes,.yes,[.profitByReading,.expediteSignature],.unknown,⟨100,120,11⟩,some money⟩

def for33 := redirect via33 33
def differentPlan := {via33 with aims := [.helpAnother,.expediteSignature]}
def uncertain := {via33 with file := papers .unknown, recognition := .unknown}

def full : Findings := ⟨true,true,true,true⟩
def quiet : Findings := ⟨true,true,false,true⟩
def hit : Answer := ⟨true,true,full,true,⟨true,full,true⟩⟩
def miss : Answer := ⟨true,true,full,true,⟨false,quiet,false⟩⟩

theorem history :
    Admissible via33.file ∧ Signed via33.file ∧ Entered via33.file ∧ Realized via33.file ∧
    Possible via33 true hit ∧ Possible for33 true miss ∧
    via33.file = for33.file ∧ via33.payment = for33.payment ∧
    receipt via33 = some (33,120) ∧ receipt for33 = some (33,120) ∧
    via33.price.extra 11 = 20 ∧ for33.price.extra 11 = 0 ∧ for33.price.extra 33 = 20 :=
  ⟨(Interest.usable_iff _).mp rfl,(SignatureUse.signed_iff _).mp rfl,
    (Interest.contract_iff _).mp rfl,(SignatureUse.realized_iff _).mp rfl,
    ⟨[hit],rfl,.head _⟩,⟨[miss],rfl,.head _⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem separate :
    report via33 true =
      some [⟨hit,.unknown,true,some (33,120),20,⟨true,true,true,true⟩⟩] ∧
    report for33 true =
      some [⟨miss,.unknown,true,some (33,120),0,⟨true,true,true,false⟩⟩] ∧
    report differentPlan true =
      some [⟨hit,.unknown,false,some (33,120),20,⟨true,false,true,true⟩⟩] ∧
    report {via33 with permitted := .yes} true =
      some [⟨hit,.yes,true,some (33,120),20,⟨true,true,true,true⟩⟩] ∧
    report {via33 with permitted := .no} true =
      some [⟨hit,.no,true,some (33,120),20,⟨true,true,true,true⟩⟩] ∧
    report {via33 with payment := none} true =
      some [⟨hit,.unknown,true,none,20,⟨true,true,true,true⟩⟩] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


def pairs (x : Input) (s : Bool) :=
  (evaluate x s).map fun rs =>
    rs.map fun a => (a.recognized,a.hidden,a.result.reproach,a.result.accepted.invoke)

def off := some [(false,false,false,false),(false,true,false,false),
  (true,false,false,false),(true,true,false,false)]

theorem matrix :
    pairs uncertain false = some [(false,false,false,false),(false,true,false,false),
      (true,false,true,false),(true,true,true,true)] ∧
    pairs uncertain true = some [(false,false,false,false),(false,true,false,false),
      (true,false,false,false),(true,true,true,true)] ∧
    pairs (redirect uncertain 33) false = off ∧ pairs (redirect uncertain 33) true = off ∧
    summary uncertain false .reproach = some .unknown ∧
    summary uncertain true .invoke = some .unknown ∧
    summary {uncertain with recognition := .yes} false .reproach = some .yes ∧
    summary {uncertain with recognition := .yes} false .invoke = some .unknown ∧
    summary {uncertain with recognition := .yes} true .reproach = some .unknown ∧
    summary (redirect uncertain 33) false .reproach = some .no :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def changedPrice (n : Nat) := {via33 with price := {via33.price with claimed := n}}
def withUse (y : Interest.Use) := {via33 with file := {via33.file with reading := some y}}
def atCut (t : Moment) := {via33 with file := {via33.file with cut := t}}
def wronglyAccepted := {via33 with file := {via33.file with accepted := some {pact with text:=8}}}
def clear := {via33 with file :=
  {via33.file with clause := {via33.file.clause with ambiguous := false}}}

theorem priceAndDocuments :
    evaluate (changedPrice 99) true = some [miss] ∧
    evaluate (changedPrice 100) true = some [miss] ∧
    evaluate (changedPrice 101) true = some [hit] ∧
    pairs clear false = some [(true,true,false,false)] ∧
    pairs wronglyAccepted false = some [(true,true,false,false)] ∧
    pairs (withUse {citation with closeId := 102}) false = some [(true,true,false,false)] ∧
    pairs (withUse {citation with act := {citation.act with time := closing.time}}) false =
      some [(true,true,false,false)] ∧
    pairs (withUse {citation with act :=
      {citation.act with what := {citation.act.what with writer := 33}}}) true =
      some [(true,true,false,false)] ∧
    pairs {via33 with file := {via33.file with reading := none}} true =
      some [(true,true,false,false)] ∧
    evaluate {via33 with file := {via33.file with log := [offer,closing,sign]}} true = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def trapAlone : Findings := ⟨true,false,false,false⟩
theorem timing :
    evaluate (atCut ⟨1,1⟩) true =
      some [⟨true,true,trapAlone,false,⟨false,trapAlone,false⟩⟩] ∧
    evaluate (atCut ⟨2,1⟩) true =
      some [⟨true,true,quiet,false,⟨false,trapAlone,false⟩⟩] ∧
    evaluate (atCut ⟨2,3⟩) true =
      some [⟨true,true,quiet,false,⟨false,quiet,false⟩⟩] ∧
    evaluate (atCut ⟨3,1⟩) true = some [hit] ∧ receipt (atCut ⟨3,1⟩) = none ∧
    evaluate {via33 with recognition := .no} true =
      some [⟨false,true,full,false,⟨false,trapAlone,false⟩⟩] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem conflict :
    evaluate {via33 with recognition := .conflict} false = some [] ∧
    evaluate {via33 with file := papers .conflict} false = some [] ∧
    evaluate (withUse {citation with ownAdvantage := .no}) true = some [] ∧
    evaluate (redirect (withUse {citation with ownAdvantage := .yes}) 33) true = some [] ∧
    summary (withUse {citation with ownAdvantage := .conflict}) true .reproach = some .conflict ∧
    evaluate {withUse {citation with ownAdvantage := .conflict} with recognition := .unknown}
      true = some [⟨false,true,full,false,⟨false,trapAlone,false⟩⟩] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem noMix {x : Input} {s : Bool} {a : Answer} (w : Possible x s a) :
    a.result.accepted.invoke = true →
      a.recognized = true ∧ a.hidden = true ∧ a.result.reproach = true := by
  intro yes
  obtain ⟨p,am,h⟩ := (read_iff w .invoke).mp yes
  exact ⟨p.1.1,h,(read_iff w .reproach).mpr ⟨p,am,fun _ => h⟩⟩




def forget (x : Input) :=
  (x.file,x.recognition,x.aims,x.permitted,x.price.original,x.price.claimed,x.payment)

theorem noRecovery (s : Bool) (q : Question) :
    ¬ ∃ recover : _ → Option Evidence,
      ∀ x : Input, Admissible x.file → Realized x.file →
        recover (forget x) = summary x s q := by
  rintro ⟨recover,all⟩
  have left := all via33 history.1 history.2.2.2.1
  have right := all for33 history.1 history.2.2.2.1
  have eq : summary via33 s q = summary for33 s q := left.symm.trans right
  cases s <;> cases q <;> change some Evidence.yes = some Evidence.no at eq <;> contradiction



def Recovered {α : Type} (f : Input → α) : Prop :=
  ∃ recover : Interest.File → α, ∀ x : Input, Admissible x.file → Realized x.file →
    recover (SignatureUse.setGain x.file (own x)) = f x

theorem qualifiedLoss :
    ¬ Recovered planned ∧ ¬ Recovered receipt ∧ ¬ Recovered Input.permitted := by
  have loses {α : Type} (f : Input → α) (x : Input)
      (same : x.file = via33.file) (gain : own x = own via33)
      (diff : f via33 ≠ f x) : ¬ Recovered f := by
    rintro ⟨recover,all⟩
    have a := all via33 history.1 history.2.2.2.1
    have b := all x (same.symm ▸ history.1) (same.symm ▸ history.2.2.2.1)
    rw [same,gain] at b
    exact diff (a.symm.trans b)
  exact ⟨loses planned differentPlan rfl rfl (by decide),
    loses receipt {via33 with payment := none} rfl rfl (by decide),
    loses Input.permitted {via33 with permitted := .no} rfl rfl (by decide)⟩



theorem oldRows :
    SignatureUse.evaluate via33.file true =
      some [⟨true,full,true,[miss.result,hit.result]⟩] ∧
    SignatureUse.evaluate (SignatureUse.setGain via33.file (own via33)) true =
      some [⟨true,full,true,[hit.result]⟩] ∧
    SignatureUse.evaluate (SignatureUse.setGain for33.file (own for33)) true =
      some [⟨true,full,true,[miss.result]⟩] :=
  ⟨rfl,rfl,rfl⟩



theorem openEffects (law effect penalty : Bool) :
    hit.result.reproach = true ∧
    ∃ z, Possible via33 true hit ∧ (comment page17 via33 hit).formalArgument = true ∧
      Concedes via33 z ∧ z.lawful = law ∧ z.otherConsequence = effect ∧
      z.otherSanction = penalty :=
  ⟨rfl,(boundary_iff ..).mpr ⟨history.2.2.2.2.1,rfl,history.2.2.1,rfl,rfl⟩⟩

end Dogma.Faith.Negotiations.PriceUse.Tests
