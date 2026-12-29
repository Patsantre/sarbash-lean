import Dogma.FaithConclusion
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Faith.Negotiations

namespace Trial
def entry (n : Nat) (k : Kind) (d := 7) (a := 10) (b := 20) : Act :=
  ⟨n,d,⟨4,n⟩,⟨a,b,k⟩⟩
def discussion := entry 1 .talks
def proposal := entry 1 (.text 8)
def signed (v : Nat) := entry 2 (.signature v) 7 20 10
def view (xs : List Act) (endAt := 3) (full := true) :=
  (assess examplePart ⟨4,endAt⟩ xs full).map fun r =>
    (r.negotiations,r.offeredAndSigned,r.formed,r.standard,r.reference)
def out (a b c : Finding) := some (a,b,c,true,(434,1))
def closed := entry 2 .contract

theorem contrast :
    view [discussion,closed]=out .observed .absent .observed ∧
    view [discussion,closed] 1=out .observed .absent .absent ∧
    view [discussion]=out .observed .absent .absent ∧
    view [closed]=out .absent .absent .observed ∧
    view [closed] 3 false=out .undocumented .undocumented .observed ∧
    view [entry 1 .talks 9,closed]=out .absent .absent .observed ∧
    view [entry 1 .talks 7 10 21,closed]=out .absent .absent .observed ∧
    view [closed,entry 3 .talks]=out .absent .absent .observed ∧
    view [entry 1 .contract,closed]=none ∧
    view [closed,discussion]=none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem differentDocuments :
    view [proposal,signed 8]=out .absent .observed .absent ∧
    view [proposal,signed 9]=out .absent .absent .absent ∧
    view [proposal,entry 2 (.signature 8)]=out .absent .absent .absent ∧
    view [proposal,signed 8,entry 3 .contract]=out .absent .observed .observed ∧
    view [proposal,signed 8,entry 3 .talks,entry 4 .contract] 4=
      out .observed .observed .observed :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
end Trial
end Dogma.Faith.Negotiations
