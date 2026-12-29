import Model


set_option autoImplicit false
namespace Life.VAsymmetry
open Model

def events : List Event :=
  [⟨1,7,1,1,.opened⟩,⟨2,7,1,2,.security 2 50 false⟩,
   ⟨3,7,2,3,.agreed .creditorAndIncoming false false⟩,
   ⟨4,7,2,4,.noticeSent 3 4⟩,⟨5,7,3,5,.noticeReceived 4⟩,
   ⟨6,7,3,6,.coverageDeadline 2 4 5⟩,⟨7,7,4,7,.coverageConsent 2 3 3⟩]
def assess (d n : Day) :=
  let p : Rules :=
    { release := .establishedUnlessDeclined,afterRefusal := .residual,
      wording := .contextual, priority := .unresolved, contractualConsent := true,
      reading := Surety.contextual, breachD := some d, breachN := some n}
  let i : Input := ⟨⟨⟨7,1,2,3,4,100,true⟩,4,events⟩,some 4,p⟩
  (evaluate i).toOption.map (fun a =>
    (a.security.original.maximum, a.security.incoming.maximum))

theorem alternating :
    assess 7 3 = some (some 0,some 50) ∧
    assess 3 7 = some (some 50,some 0) := ⟨rfl,rfl⟩

end Life.VAsymmetry
