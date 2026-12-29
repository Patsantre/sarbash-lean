import Dogma.ThirdInKindTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
namespace Dogma.ThirdInKind.Tests
def secondNotice := {letter with reached:=some ⟨4,2⟩}
def opinion (ls : List Cession.Mail.Letter) :=
  hearing book author10 .citation {} ⟨.writing,ls,[]⟩ .basis later

theorem restricts (q p r e a b)
    (inc : ∀ d ∈ Cession.Defence.arrivals a [(event q).move] q.cut,
      d ∈ Cession.Defence.arrivals b [(event q).move] q.cut)
    (h : defence q p b r e = true) : defence q p a r e = true := by
  obtain ⟨u,v,w,x,y,z,i,j,k,l,s,t⟩ := (defence_iff ..).mp h
  refine (defence_iff ..).mpr ⟨u,v,w,x,y,z,i,j,k,l,fun d m => s d (inc d m),?_⟩
  exact t.imp_right (fun f d m => f d (inc d m))

theorem withTwo :
    opinion []=some (ten,true) ∧
    opinion [letter]=some (ten,false) ∧
    opinion [secondNotice]=some (ten,true) ∧
    opinion [letter,secondNotice]=some (ten,false) ∧
    opinion [secondNotice,letter]=some (ten,false) ∧
    opinion [{letter with addressed:=11},secondNotice]=some (ten,true) ∧
    opinion [{letter with names:=31},secondNotice]=some (ten,true) ∧
    opinion [{letter with written:=false},secondNotice]=some (ten,true) := by
  repeat' first | apply And.intro | rfl

end Dogma.ThirdInKind.Tests
