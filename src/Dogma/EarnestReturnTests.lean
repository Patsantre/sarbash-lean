import Dogma.EarnestReturnCash
import Dogma.EarnestThreeTests
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
namespace Dogma.Earnest.Restore.Trial
open Bargain (Case)
open Bargain.Trial (x y d part advance)
open Impediment (Risk Loss)
def u : Moment := ⟨6,1⟩
def mark (x : Case) (p : Person) : Consent :=
  ⟨80,rest x u,u,p,true,⟨5,3⟩,⟨7,0⟩⟩
def pair (x : Case) : Ending := ⟨80,u,.mutual [mark x 1,mark x 2]⟩
def lost (x : Case) : Loss := ⟨rest x u,u,true,⟨false,false,true⟩⟩
def free : Risk := ⟨false,false,false⟩
def event (l : Loss) (r : Risk := free) : Ending := ⟨80,u,.casualty ⟨true,false,true⟩ l r⟩
def view (x : Case) (e : Ending) (v : Syntax := .combined) (r : Reach := .obligation) :=
  answer x e d d r v
theorem signing :
    view x (pair x)=some .refund ∧
    view x (pair x) .combined .contract=some .afterStart ∧
    view x ⟨80,u,.mutual [mark x 1,mark x 1]⟩=none ∧
    view x ⟨80,u,.mutual [mark x 1,{mark x 2 with instrument:=81}]⟩=none ∧
    view x ⟨80,u,.mutual [mark x 1,{mark x 2 with subject:={rest x u with deal:=8}}]⟩=none ∧
    answer x (pair x) u u .obligation .combined=none ∧
    view part (pair x)=none ∧ view part (pair part) .detached=some .afterStart ∧
    view y (pair y)=none ∧ view {x with folder:=advance.folder} (pair x)=none := by
  repeat' first | apply And.intro | rfl

theorem loss :
    view x (event (lost x))=some .refund ∧
    view part (event (lost part))=some .afterStart ∧
    view part (event (lost part)) .detached=some .refund ∧
    view part (event (lost x)) .detached=none ∧
    view x (event {lost x with routes:=⟨false,false,false⟩})=none ∧
    view x (event {lost x with routes:=⟨false,true,true⟩})=none ∧
    view x (event (lost x) ⟨false,true,false⟩)=none ∧
    view x (event (lost x) ⟨true,false,false⟩)=none ∧
    view x ⟨80,u,.casualty ⟨false,false,true⟩ (lost x) free⟩=none ∧
    view y (event (lost y)) .detached=none := by
  repeat' first | apply And.intro | rfl

def b : Bond := ⟨80,7,80,.statute,2,1,.doAct,.money 1,10⟩
def first := Exchange.sent b 4 31 ⟨6,2⟩
def last := Exchange.sent b 6 32 ⟨7,3⟩
def run (xs : Events) (t : Moment := d) := balance x (pair x) t d .obligation .combined xs
theorem once :
    run [first,last] u=some (b,0,10) ∧
    run [first,last] first.time=some (b,4,6) ∧
    run [first,last]=some (b,10,0) ∧ run [last,first]=none ∧
    run [first,{last with uid:=31}]=none ∧ run [{first with uid:=x.down}]=none ∧
    run [first,Exchange.sent b 7 32 last.time]=none ∧
    run [{first with time:=u}]=none ∧
    run [{first with what:={first.what with recipient:=3}}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Earnest.Restore.Trial
