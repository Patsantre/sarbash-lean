import Dogma.CreditorAgreement
import Dogma.CreditPoolTests
set_option autoImplicit false
namespace Dogma.Rank.Order.Pool.Terms.Trials

def a : Clause Atom := .atom (.calls 30)
def b : Clause Atom := .atom (.calls 20)
def one : Clause Atom := .either a b
def little (cs : List (Clause Atom)) : Draft :=
  ⟨32,10,1,3,false,[pact.senior,pact.junior],cs⟩
def both (d : Draft) : Signs := [(20,d),(30,d)]
def options (cs : List (Clause Atom)) := run (little cs) (both (little cs))



theorem pairs :
    (options [one,.deny a]).isEmpty=false ∧ (options [one,.deny b]).isEmpty=false ∧
    (options [.deny a,.deny b]).isEmpty=false ∧
    (options [one,.deny a,.deny b])=[] ∧
    ⟨[(pact.senior,1),(pact.junior,2)],[]⟩ ∈ options [.deny a,.deny b] := by decide

theorem incompatible :
    ¬Compatible (Space (little [one,.deny a,.deny b])) means [one,.deny a,.deny b] := by
  rintro ⟨x,_,h⟩
  have disj : Accepts means x a ∨ Accepts means x b := h one (by simp)
  exact disj.elim (h (.deny a) (by simp)) (h (.deny b) (by simp))

def term := Clause.both one (.atom (Atom.band 20 2 2))
def newText := little [term]
def altered := little [.both one (.atom (.band 20 1 1))]
def alien := little [.deny (.atom (.calls 10))]
def twice := {newText with claims:=[pact.senior,pact.junior,credit 19 20 60]}

theorem revision :
    (run newText (both newText)).length=3 ∧
    run altered (both newText)=[] ∧
    run altered [(30,newText),(20,altered)]=[] ∧
    (run altered (both altered)).length=3 ∧
    run alien (both alien)=[] ∧
    run newText [(20,newText),(20,newText)]=[] := by decide

theorem twoClaims :
    requests (parties twice)=[[],[20],[30],[30,20]] ∧
    (run twice (both twice)).length=9 ∧
    ⟨[(pact.senior,1),(pact.junior,1),(credit 19 20 60,1)],[20]⟩ ∈ run twice (both twice) ∧
    ⟨[(pact.senior,1),(pact.junior,1),(credit 19 20 60,1)],[20,20]⟩ ∉ run twice (both twice) := by decide

def three (q : Bool) : Draft :=
  ⟨31,10,1,40,q,[bank3,pact.senior,pact.junior],[.atom (.band 40 15 18)]⟩
def allThree (d : Draft) : Signs := [(20,d),(30,d),(40,d)]
def spread : Behaviour := ⟨(Pool.Tests.offer 17 11 12).rows,[20]⟩

theorem shares : spread ∈ run (three false) (allThree (three false)) := by
  rw [run_iff,←authorized_iff]
  refine ⟨by decide,⟨by decide,?_,fun p => p==20,by decide⟩,?_⟩
  · exact (Pool.exact ..).mp (by decide)
  · simp only [three,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ rfl
    exact (observe_iff ..).mp (by decide)

theorem priority :
    run (three true) (allThree (three true))=[] ∧
    projection (three false) spread=Pool.Tests.offer 17 11 12 ∧
    accepted (projection (three false) spread) []=false ∧
    accepted (projection (three false) spread)
      (Pool.Tests.signedBy (Pool.Tests.offer 17 11 12))=true := by decide

end Dogma.Rank.Order.Pool.Terms.Trials
