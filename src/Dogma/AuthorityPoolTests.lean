import Dogma.AuthorityPoolStable

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
namespace Dogma.Cession.AuthorityThen.Pool.Tests
open Holder.Document Warranty Warranty.Classification


def debt : Right :=
  ⟨⟨7,17,21,.agreement,4,1,.doAct,.money 1,100⟩,.ordinary,⟨⟨20,1⟩,some 11,some 12⟩⟩
def d4 : Moment := ⟨4,1⟩
def d5 : Moment := ⟨5,1⟩
def d6 : Moment := ⟨6,1⟩
def k : Moment := ⟨8,2⟩
def firstMove : Move := ⟨41,17,7,4,1,3,d4⟩
def lastMove : Move := ⟨42,17,7,4,1,2,d5⟩
def before (d : Moment) : Book := ⟨d,d,[debt.b]⟩
def recordOf (ws : List Window) : Roll := ⟨debt,1,ws,⟨6,2⟩,⟨6,3⟩,true⟩
def openFrom (t : Moment) : Window := ⟨t,none,none⟩
def regular := recordOf [openFrom d4]
def paper (m : Move) : Draft :=
  ⟨m,9,debt,
    ⟨⟨100+m.id,50+m.id,m.id,.agreement,m.old,m.next,.doAct,.right m.key,100⟩,
     ⟨200+m.id,50+m.id,m.id,.agreement,m.next,m.old,.doAct,.money 1,73⟩⟩⟩
def evidence (x : Draft) (d : Moment) : List Proof :=
  [⟨x,.assignor,1,x.m.next,true,d,⟨6,3⟩,.yes⟩,
   ⟨x,.assignee,x.m.next,1,true,d,⟨6,3⟩,.yes⟩]
def saleOf (x : Draft) (d : Moment) (r : Roll) : Sale := ⟨x,evidence x d,r,{}⟩
def a (r : Roll) := saleOf (paper firstMove) ⟨4,0⟩ r
def c (r : Roll) := saleOf (paper lastMove) ⟨5,0⟩ r
def alone (r : Roll) : Inquiry := ⟨before d5,c r,none⟩
def together (l r : Roll) : Inquiry := ⟨before d4,c r,some (a l)⟩
def requests (q : Inquiry) := assess q k d5 k {}
def auth : Request := ⟨lastMove,2,1,.authority,.separateCondition⟩
def oldDeal : Request := ⟨lastMove,2,1,.prior firstMove,.separateCondition⟩

def past : Window := ⟨⟨1,0⟩,some ⟨2,0⟩,none⟩
def withdrawn : Window := ⟨⟨3,0⟩,none,some d5⟩
def left := recordOf [past,withdrawn]
def flipped := recordOf [withdrawn,past]
def unseenCopy := {regular with known:=⟨8,3⟩}
def startLate := recordOf [openFrom d5]
def blank := {regular with complete:=false}
def moved (l r : Roll) := evaluate (together l r) k d5 k {}
def extra (l r : Roll) (ws : List Roll) := evaluate (together l r) k d5 k {} ws

theorem order :
    requests (together left flipped)=[oldDeal] ∧
    moved left flipped=[oldDeal,auth] ∧ moved flipped left=[oldDeal,auth] ∧
    moved left left=[oldDeal,auth] ∧ extra left flipped [left,flipped,left]=[oldDeal,auth] ∧
    moved left (recordOf [past,withdrawn,withdrawn])=[oldDeal,auth] := by
  repeat' first | apply And.intro | rfl

theorem earlier :
    requests (together unseenCopy regular)=[] ∧ moved unseenCopy regular=[oldDeal] ∧
    moved regular unseenCopy=[oldDeal] ∧ moved unseenCopy unseenCopy=[] ∧
    moved blank blank=[] ∧ extra blank blank [left]=[oldDeal,auth] ∧
    extra blank blank [{left with who:=99}]=[] ∧
    extra blank blank [{left with right:={debt with terms:={debt.terms with due:=⟨21,1⟩}}}]=[] ∧
    evaluate (together unseenCopy unseenCopy) ⟨8,3⟩ d5 ⟨8,3⟩ {}=[oldDeal] := by
  repeat' first | apply And.intro | rfl

theorem conflicts :
    moved left startLate=[] ∧ moved startLate left=[] ∧
    moved left regular=[oldDeal] ∧ moved regular left=[oldDeal] ∧
    moved left {regular with known:=⟨8,3⟩}=[oldDeal,auth] ∧
    evaluate (alone left) k d5 k {}=[auth] ∧ evaluate (alone left) k d5 k {} [regular]=[] ∧
    evaluate (together left flipped) k ⟨5,0⟩ k {}=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.AuthorityThen.Pool.Tests
