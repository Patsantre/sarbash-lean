import Dogma.OffsetRelayTests



set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 4500000
namespace Dogma.Offset.Relay
open Tests

def fundAt (u : Nat) := withX {x with claim:={x.claim with b:={x.claim.b with units:=u}}}

theorem lastUnit :
    report (words fixed) (fundAt 29) [b,c]=some ([29,0],71,20,1,50,0,25) ∧
    report (words fixed) (fundAt 30) [b,c]=some ([30,0],70,20,0,50,0,25) ∧
    report (words fixed) (fundAt 31) [b,c]=some ([30,1],69,20,0,49,0,25) ∧
    report (words fixed) (fundAt 31) [c]=some ([30],70,20,30,20,1,25) ∧
    report (words fixed) facts [b,changeText {c.doc.n.what with amount:=9}]=
      some ([30,9],61,20,0,41,1,25) := by
  repeat' first | apply And.intro | rfl

theorem cannotBeThirty {w xs r} (h : evaluate w (fundAt 31) xs = some r)
    (a : r.book.used.one.one = 30) : r.book.used.two.one ≤ 1 := by
  have k := (noDouble h .one).1
  change r.book.used.one.one+r.book.used.two.one ≤ 31 at k
  omega

end Dogma.Offset.Relay
