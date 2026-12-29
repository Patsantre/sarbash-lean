import Dogma.FarmCourse
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace Dogma.Plural.Farm.Mandate
open Choice (switch father)
def receipt (a : Agreement) (l := some letter) := statement .externalBasis .individual (some a) l (hand 100)
def over := some {letter with endedAt:=some ⟨5,3⟩}
theorem orders :
    receipt switch=some ⟨70,100,100,0,0⟩ ∧
    receipt (split .law)=receipt switch ∧
    receipt switch none=some ⟨70,70,70,30,30⟩ ∧
    receipt switch over=receipt switch none ∧
    receipt (split .proceeds)=some ⟨50,100,100,0,0⟩ ∧
    receipt {switch with contents:=[(20,100)]}=none ∧
    receipt {switch with contents:=[(20,30),(20,70)]}=none ∧
    receipt {switch with contents:=[(20,30),(21,80)]}=none ∧
    lease .externalBasis (some {tenant .law with contents:=[(11,30),(10,70)]})=some 30 := by
  repeat' first | apply And.intro | rfl

def q := Choice.one .externalBasis tractor .holders switch
def atFive (ps : List Cash) (l := some letter) :=
  books l ⟨5,4⟩ ps q

def first := {father 30 with time:=⟨5,2⟩}
theorem twoPeople :
    atFive [hand 100,father 30]=[⟨[⟨hand 100,30,70,0⟩,⟨father 30,0,0,30⟩],⟨0,0⟩⟩] ∧
    atFive [first,hand 100]=[⟨[⟨first,30,0,0⟩,⟨hand 100,0,70,30⟩],⟨0,0⟩⟩] ∧
    atFive [hand 100] over=[⟨[⟨hand 100,0,70,30⟩],⟨30,0⟩⟩] ∧
    atFive [hand 100] none=atFive [hand 100] over ∧
    atFive [hand 100,father 30] none=
      [⟨[⟨hand 100,0,70,30⟩,⟨father 30,30,0,0⟩],⟨0,0⟩⟩] ∧
    atFive [hand 100,{father 30 with uid:=8}]=[] ∧
    atFive [hand 100,{father 30 with time:=⟨5,3⟩}]=[] ∧
    atFive [hand 100,{father 30 with time:=⟨5,3⟩,deal:=18}]=atFive [hand 100] ∧
    atFive [hand 100,{father 30 with time:=⟨5,5⟩}]=atFive [hand 100] := by
  repeat' first | apply And.intro | rfl

theorem eighty :
    (atFive [hand 80]).length=21 ∧
    ⟨[⟨hand 80,10,70,0⟩],⟨20,0⟩⟩ ∈ atFive [hand 80] ∧
    ⟨[⟨hand 80,30,50,0⟩],⟨0,20⟩⟩ ∈ atFive [hand 80] ∧
    ⟨[⟨hand 80,30,70,0⟩],⟨0,0⟩⟩ ∉ atFive [hand 80] ∧
    atFive [hand 80] none=[⟨[⟨hand 80,0,70,10⟩],⟨30,0⟩⟩] := by decide

theorem limitsForEighty (b) (h : b ∈ atFive [hand 80]) :
    b.unpaid.father+b.unpaid.son=20 ∧
    ∃ r, b.entries=[r] ∧ 10≤r.forFather ∧ r.forFather≤30 ∧
      50≤r.forSon ∧ r.forSon≤70 ∧ r.extra=0 := by
  obtain ⟨_,x,y,k,_,g⟩ := (books_iff ..).mp h
  change some [(20,30),(21,70)]=some [(20,x),(21,y)] at k
  simp at k
  obtain ⟨rfl,rfl⟩ := k
  change Course _ _ [hand 80] b at g
  cases g with
  | @paid _ _ _ r z u w =>
    cases w
    have v : r.forFather≤30 := u.2.1
    have j : r.forSon≤70 := u.2.2.1
    have t : r.forFather+r.forSon=80 := u.2.2.2.1
    have l : r.forFather+r.forSon+r.extra=80 := u.2.2.2.2
    refine ⟨?_,r,rfl,by omega,v,by omega,j,by omega⟩
    simp only [add,reduce]
    omega
end Dogma.Plural.Farm.Mandate
