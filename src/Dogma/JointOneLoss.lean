import Dogma.JointStatutoryTests
import Dogma.AllPayers


set_option autoImplicit false
namespace Dogma.Plural.JointDuty.Statutory
open Passive (Step)

def commonTime (t : Moment) (xs : List Cause) := xs.all (fun x => x.damage==t)
def later (b : Passive.Debt) (d t : Moment) (ps : List Step) :=
  (Trace.snapshot ps b.file.deal t).all fun e =>
    Passive.paid b e==0 || d.earlier e.time

def askFor (f : File) (d t seen : Moment) (xs : List Cause) (ps : List Step)
    (k p : Person) (n : Nat) :=
  let b := damages f seen xs
  if commonTime d xs && d.through t && t.through seen && later b d t ps then
    Passive.Collection.ask b t ps k [p] n
  else none

theorem dated (f d t seen xs ps k p n) :
    askFor f d t seen xs ps k p n=some true ↔
      (∀ x∈xs,x.damage=d) ∧ d.through t=true ∧ t.through seen=true ∧
      (∀ e∈Trace.snapshot ps f.deal t,0<Passive.paid (damages f seen xs) e →
        d.earlier e.time=true) ∧
      Passive.Collection.ask (damages f seen xs) t ps k [p] n=some true := by
  have cmp (e : Step) :
      ((Passive.paid (damages f seen xs) e==0 || d.earlier e.time)=true) ↔
      (0<Passive.paid (damages f seen xs) e → d.earlier e.time=true) := by
    cases Passive.paid (damages f seen xs) e <;> simp
  unfold askFor
  dsimp only
  split <;> rename_i g
  · simp only [Bool.and_eq_true,commonTime,List.all_eq_true,beq_iff_eq,later,cmp] at g
    obtain ⟨⟨⟨a,b⟩,c⟩,u⟩ := g
    exact ⟨fun z => ⟨a,b,c,u,z⟩,fun h => h.2.2.2.2⟩
  · refine iff_of_false (by simp) ?_
    rintro ⟨a,b,c,u,_⟩
    exact g (by simp only [Bool.and_eq_true,commonTime,List.all_eq_true,beq_iff_eq,later,cmp]
                exact ⟨⟨⟨a,b⟩,c⟩,u⟩)

theorem both {f d t seen xs ps k p n}
    (h : askFor f d t seen xs ps k p n=some true) :
    persons f seen xs=true ∧
    (∀ q ∈ f.group.payers.ids, askFor f d t seen xs ps k q n=some true) := by
  obtain ⟨a,b,c,l,r⟩ := (dated ..).mp h
  obtain ⟨v,j,_,_,_,n1,n2,part⟩ := (Passive.Collection.filed ..).mp r
  have r1 : Supported (damages f seen xs).why := v.2.2.1
  simp [Supported,damages] at r1
  refine ⟨r1,fun q i => (dated ..).mpr ⟨a,b,c,l,?_⟩⟩
  exact (Passive.Collection.everybody v j q i).mpr ⟨n1,n2,part⟩

namespace Tests
def payment (u i p n : Nat) : Step := ⟨u,17,⟨4,i⟩,⟨7,.paid p 20 (.money 1) n⟩⟩
def first := payment 81 2 10 23
def last := payment 82 3 11 19
def plea (w : Cause) (x : Step) (p n : Nat) :=
  askFor loss ⟨4,1⟩ ⟨4,3⟩ ⟨5,2⟩ [a,w] [x,last] 20 p n

theorem oneEpisode :
    plea b first 10 58=some true ∧ plea b first 11 58=some true ∧
    plea b first 10 59=some false ∧ plea b first 11 59=some false ∧
    plea {b with act:=⟨4,3⟩,damage:=⟨5,1⟩} first 10 58=none ∧
    plea {b with act:=⟨4,0⟩} first 11 58=some true ∧
    plea b (payment 81 0 10 23) 11 58=none ∧
    plea b (payment 81 1 10 23) 11 58=none ∧
    plea b first 12 58=some false := by decide
end Tests
end Dogma.Plural.JointDuty.Statutory
