import Dogma.GuaranteeMention
set_option autoImplicit false
namespace Dogma.Guarantee.Unified
open Guarantee.Call Guarantee.Review Guarantee.Ledger



def fullFile (x : Inquiry) (f : Request) :=
  f.main.annexes.all fun a => a.conforms==some true && uniquePaper x f .demand a.kind &&
    x.stamps.any (fun s => selected .demand f s && s.exhibit==a.kind && sound x.since s)

theorem fullFile_iff (x f) : fullFile x f=true ↔
    ∀ a ∈ f.main.annexes, a.conforms=some true ∧ uniquePaper x f .demand a.kind=true ∧
      ∃ s ∈ x.stamps, selected .demand f s=true ∧ s.exhibit=a.kind ∧ s.form=true ∧
        s.contents=true ∧ s.particulars=true ∧ ∀ d, x.since=some d → d≤s.dated := by
  cases h : x.since <;>
    simp [fullFile,List.all_eq_true,List.any_eq_true,sound,h,Option.all,and_assoc]

def withInspection (x : Inquiry) (f : Request) (e : Item Payment) (t : Moment) :=
  if fullFile x f then scene x f e t else none

theorem inspection_iff (x f e t z) : withInspection x f e t=some z ↔
    fullFile x f=true ∧ Conditions x f e t ∧
    z=(x.payable-e.what.units,f.requested-e.what.units,e.what.units) := by
  simp only [withInspection,←scene_iff]
  split <;> simp_all

theorem stronger (x f e t z m) (h : withInspection x f e t=some z) :
    usingLetter .supported m x f e t=some z := by
  obtain ⟨all,cond,out⟩ := (inspection_iff ..).mp h
  obtain ⟨_,_,_,_,_,tell,_⟩ := (form_iff ..).mp cond.1.2.2.1
  refine (usingLetter_iff ..).mpr ⟨?_,cond,out⟩
  rcases tell with b|⟨k,i,w⟩
  · exact .inl b
  · exact .inr ⟨k,i,w,.inr (.inl (((fullFile_iff ..).mp all k i).1))⟩

def eight := {old with exhibit:=8}
def scan (s : List Appearance) (own := false) :=
  withInspection {audit with stamps:=old :: s} (record (some true) own)
    Recourse.order Recourse.time

theorem optional :
    usingLetter .supported false {audit with stamps:=[old,{eight with form:=false}]}
      (record (some true) false) Recourse.order Recourse.time=some (0,0,100) ∧
    scan []=none ∧ scan [eight]=some (0,0,100) ∧
    scan [{eight with actual:=some false}]=some (0,0,100) ∧
    scan [{eight with form:=false}]=none ∧ scan [{eight with particulars:=false}]=none ∧
    scan [{eight with contents:=false}] true=none ∧
    scan [{eight with demand:=88}]=none ∧ scan [{eight with dated:=10}]=none ∧
    scan [eight,eight]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Unified
