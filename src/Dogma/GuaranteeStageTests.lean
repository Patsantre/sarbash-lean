import Dogma.GuaranteeStage
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 14000
namespace Dogma.Guarantee.Revision.Reserved.Stage
def piece (k qty pos : Nat) : Item Dogma.Delivery :=
  ⟨k,7,⟨13,pos⟩,⟨11,2,1,.money 1,qty⟩⟩
def paid := piece 41 30 1
def judgment : Act := ⟨7,7,⟨13,1⟩,true,true⟩

theorem proportion :
    lower [paid] 70=true ∧ lower [paid] 60=false ∧ lower [] 100=false ∧
    lower [piece 11 12 0,piece 12 18 1] 70=true ∧
    lower [piece 11 12 0,piece 11 18 1] 70=false ∧
    lower [piece 8 30 1] 70=false ∧ lower [piece 41 30 3] 70=false ∧
    lower [{paid with what:={paid.what with recipient:=3}}] 70=false ∧
    lower [piece 41 100 1] 0=false := by
  repeat' first | apply And.intro | rfl

theorem ground :
    revoke [judgment]=true ∧ revoke []=false ∧
    revoke [{judgment with invalid:=false}]=false ∧
    revoke [{judgment with judicial:=false}]=false ∧
    revoke [{judgment with contract:=6}]=false ∧
    revoke [{judgment with source:=8}]=false ∧
    revoke [{judgment with whenIssued:=⟨13,3⟩}]=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Revision.Reserved.Stage
