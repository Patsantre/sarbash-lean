import Dogma.HelperBasisEarlier
import Dogma.HelperBasisTests
set_option autoImplicit false
namespace Dogma.Foreign.HelperBasis.Ahead.Probe
open Actor PersonalOffer
open HelperBasis.Tests (log silent)

def garden9 := garden false false
def order : Purchase := ⟨10,20,30,61,61,⟨2,1⟩,⟨9,1⟩,true,true,true,true⟩
def offered : File :=
  ⟨garden9.frame,garden9.due,false,[],false,
    some ⟨garden9.frame.principal,garden9.frame.proposal,.fertilizer order⟩⟩
def terms : Early.Setting := ⟨garden9.frame.principal,false,false,[⟨7,.terms,true⟩],false⟩
def offeredAt : Journal := ⟨⟨9,1⟩,[]⟩
def later := {offered with due:=⟨9,1⟩}
def judge (f := offered) (x := some terms) (j := offeredAt)
    (v := Reading.examples) (s := Early.Scope.both) := run v f .enforced j s x
def undecided := {silent with mode:=.unresolved}

theorem gardenCase :
    offered.due=⟨9,9⟩ ∧ offered.frame.proposal.time=⟨9,1⟩ ∧
    evaluate .examples offered .enforced offeredAt=none ∧
    asOffered offered order=garden9 ∧ neighbourFile offered order=true ∧
    grounds .examples (asOffered offered order)=[.management] ∧
    judge offered=some (.prior .yes,silent) ∧
    judge offered (some terms) offeredAt .listed=some (.prior .yes,undecided) ∧
    judge later=some (.due,silent) ∧
    judge {offered with personal:=[.essence]}=some (.prior .yes,{silent with mode:=.mayDecline}) := by
  repeat' first | apply And.intro | rfl

def rules (xs : List Early.Rule) := some {terms with rules:=xs}
def mixed := some {terms with creditorBusiness:=true,rules:=[]}
theorem missing :
    judge offered none=some (.missing,undecided) ∧
    judge offered (rules [⟨7,.terms,false⟩])=some (.prior .no,undecided) ∧
    judge offered (rules [⟨7,.terms,false⟩,⟨7,.terms,true⟩])=some (.prior .clash,undecided) ∧
    judge offered (some {terms with claim:={terms.claim with deal:=18}})=some (.different,undecided) ∧
    judge offered mixed offeredAt .examples .both=some (.prior .yes,silent) ∧
    judge offered mixed offeredAt .examples .either=some (.prior .no,undecided) ∧
    judge {offered with exhibit:=some ⟨offered.frame.principal,offered.frame.proposal,
        .fertilizer {order with arrived:=62}⟩}=none := by
  repeat' first | apply And.intro | rfl

theorem independent :
    judge offered (some terms) (log .accept)=some (.prior .yes,
      {silent with reply:=some .accept,received:=some true}) ∧
    judge offered (some terms) (log .decline)=some (.prior .yes,
      {silent with reply:=some .decline,received:=some false}) ∧
    judge offered none (log .accept)=some (.missing,
      {undecided with reply:=some .accept,received:=some true}) ∧
    judge offered (some terms) ⟨⟨9,0⟩,[]⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.HelperBasis.Ahead.Probe
