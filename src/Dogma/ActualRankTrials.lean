import Dogma.ActualRankUnits
import Dogma.TeamReimburseTests

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.Series.Trials
open Cases (signed)
open Account.Tests (line)
open Refund.Test (transfer)

def file (v : Form) (ls : List Line) (w : Person → Nat := fun _ => 1)
    (sh : Allocation.Sheet := Allocation.single) : File :=
  ⟨⟨v,signed v,⟨4,0⟩,⟨4,3⟩,⟨5,3⟩,2,ls,[],w⟩,none,sh⟩
def back (x : File) (es : List Line) := {x with c:={x.c with returns:=es}}
def bankOf (x : File) (es : List Line) := {x with c:={x.c with bank:=es}}
def atCut (x : File) (t : Moment) := {x with c:={x.c with cut:=t}}
def row (x : File) (j : Person) (v := Reading.author) (a := Pact.ordinary) :=
  (answer x v a j).map fun p => p.2.2.2

def three : Form := ⟨⟨loan 7 120,[2,3,4],76⟩,[⟨2,30⟩,⟨3,30⟩,⟨4,60⟩],false,.silent⟩
def weights (j : Person) := j-1
def split90 := file three [line 1 0 2 30,line 2 2 3 30,line 3 2 4 60] weights
def flat90 := file three [line 1 0 2 30,line 3 2 3 90] weights
  (fun id => if id=103 then some [⟨3,30⟩,⟨4,60⟩] else none)
def after9 := back split90 [transfer 1 4 9]
def once9 := back flat90 [transfer 1 4 9]
def z90 : Promise.Result := ⟨0,90,0⟩

theorem b1144 :
    ask (atCut after9 ⟨4,1⟩) [2]=some 90 ∧ ask (atCut after9 ⟨4,2⟩) [2]=some 60 ∧
    ask after9 [0]=some 0 ∧ ask after9 [2,3,4]=some 0 ∧
    prior after9.c=30 ∧ expense after9.c=90 ∧
    Pair.outlay after9.c 3=0 ∧ Pair.outlay after9.c 4=0 ∧
    external once9=some (.all,z90) ∧ external after9=none ∧
    query after9 .author .ordinary 4=none ∧
    assess (atCut after9 ⟨4,2⟩)=none ∧ assess after9=some (.all,z90) ∧
    row (atCut after9 ⟨4,3⟩) 4=some (0,270,6) ∧ row (atCut after9 ⟨5,0⟩) 4=some (0,270,6) ∧
    row (atCut after9 ⟨5,1⟩) 4=some (0,216,6) ∧
    row after9 2=some (90,0,6) ∧ row after9 3=some (0,180,6) ∧
    row after9 4=some (0,216,6) ∧ received after9.c=9 ∧
    mixed 90 6=(15,0) ∧ mixed 180 6=(30,0) ∧ mixed 216 6=(36,0) := by
  repeat' first | apply And.intro | rfl

theorem one_or_two :
    assess once9=assess after9 ∧ ∀ v a i, answer once9 v a i=answer after9 v a i := by
  have orig := ((assess_iff once9 .all z90).mp rfl).1
  have now := ((assess_iff after9 .all z90).mp rfl).1
  apply split_invariant (x:=once9) (y:=after9) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ orig now (by decide)
  refine ⟨[line 1 0 2 30],[],[line 3 2 3 90],[line 2 2 3 30,line 3 2 4 60],rfl,rfl,?_,?_,rfl⟩
  · simp [line];rfl
  · simp [line];rfl

theorem rows1144 (i k t d : Nat) :
    answer after9 .author .ordinary i=some (.all,z90,.proportional,k,t,d) ↔
    d=6 ∧ ((i=2 ∧ k=90 ∧ t=0) ∨ (i=3 ∧ k=0 ∧ t=180) ∨ (i=4 ∧ k=0 ∧ t=216)) := by
  constructor
  · intro h
    have w := ((closed after9 i k t d).mp h).2.2.2.1
    have cases3 : i=2 ∨ i=3 ∨ i=4 := by
      change i ∈ ([2,3,4] : List Nat) at w
      simpa using w
    rcases cases3 with rfl|rfl|rfl
    · change some (Rule.all,z90,Method.proportional,90,0,6)=_ at h
      simp at h
      omega
    · change some (Rule.all,z90,Method.proportional,0,180,6)=_ at h
      simp at h
      omega
    · change some (Rule.all,z90,Method.proportional,0,216,6)=_ at h
      simp at h
      omega
  · rintro ⟨rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ <;> rfl

theorem budget1144 (n q : Nat) :
    feasible after9 .author .ordinary n q=true ↔ q≤66 ∧ n+q≤81 := by
  change decide (q≤66 ∧ n+q+9≤90)=true ↔ _
  rw [decide_eq_true_eq]
  omega


theorem sender1145c :
    row (back split90 [transfer 1 3 9]) 2=some (90,0,6) ∧
    row (back split90 [transfer 1 3 9]) 3=some (0,126,6) ∧
    row (back split90 [transfer 1 3 9]) 4=some (0,270,6) ∧
    feasible after9 .author .ordinary 15 66=true ∧
    feasible after9 .author .ordinary 16 66=false ∧
    feasible after9 .author .ordinary 14 67=false ∧
    row (back split90 [transfer 1 4 9,transfer 2 3 30,transfer 3 4 36]) 4=some (0,0,6) ∧
    row (back split90 [transfer 1 4 9,transfer 2 3 31,transfer 3 4 35]) 4=none := by
  repeat' first | apply And.intro | rfl

def replaceSecond (e : Line) :=
  bankOf after9 [line 1 0 2 30,e,line 3 2 4 60]

theorem attacks1144 :
    row after9 0=none ∧ row after9 1=none ∧ row after9 7=none ∧
    assess (replaceSecond (line 2 3 3 30))=none ∧
    assess (replaceSecond {line 2 2 3 30 with uid:=101})=none ∧
    assess (replaceSecond (line 2 2 3 30 true 3))=none ∧
    assess (replaceSecond (line 2 2 3 31))=none ∧
    assess (replaceSecond (line 2 2 3 30 false))=some (.all,⟨30,60,30⟩) ∧
    row (replaceSecond (line 2 2 3 30 false)) 4=none ∧
    row (replaceSecond (line 2 2 3 29)) 4=none ∧
    assess (bankOf after9 [line 1 2 3 30,line 2 0 2 30,line 3 2 4 60])=none ∧
    row (back split90 [{transfer 1 4 9 with time:=⟨4,3⟩}]) 4=none ∧
    row (back split90 [{transfer 1 4 9 with uid:=102}]) 4=none ∧
    row (back flat90 [{transfer 1 4 9 with uid:=102}]) 4=some (0,216,6) ∧
    row (back split90 [transfer 1 4 9 3]) 4=none ∧
    row (back split90 [transfer 1 4 46]) 3=none ∧
    row after9 4 .author .unspecified=none ∧ row after9 4 .author .ownExpense=none ∧
    row after9 3 .author (.redistribute (fun i => if i=4 then 0 else i))=none := by
  repeat' first | apply And.intro | rfl

def shares237 : Pact := .redistribute (fun i => if i=2 then 2 else if i=3 then 3 else 7)
def thirds : File := ⟨{Refund.Test.thirds with returns:=[transfer 1 3 33]},none,Allocation.single⟩
def uneven := bankOf after9 [line 1 0 2 30,line 2 2 3 29,line 3 2 3 61]
def uneven90 := {uneven with sheet:=(fun id => if id=103 then some [⟨3,1⟩,⟨4,60⟩] else none)}

theorem mixed1144 :
    row after9 2 .author shares237=some (180,0,12) ∧
    row after9 3 .author shares237=some (0,270,12) ∧
    row after9 4 .author shares237=some (0,522,12) ∧
    mixed 270 12=(22,6) ∧ mixed 522 12=(43,6) ∧
    fits once9 .author shares237 15 66=true ∧
    feasible after9 .author shares237 15 66=false ∧
    feasible after9 .author shares237 16 65=true ∧
    row thirds 2=some (100,0,3) ∧ row thirds 3=some (0,1,3) ∧
    row (back thirds [transfer 1 3 34]) 3=none ∧
    row uneven 3=none ∧ row uneven90 3=some (0,180,6) ∧
    (29*2)/6 + (61*2)/6 = (29 : Nat) ∧ (90*2)/6 = (30 : Nat) := by
  repeat' first | apply And.intro | rfl

theorem fractional_limit (q : Nat) :
    Collect after9 .author shares237 .all z90 .proportional 12 q ↔ q≤65 := by
  have e : answer after9 .author shares237 4=some (.all,z90,.proportional,0,522,12) := rfl
  exact collect_iff e q

def pairForm (cap : Nat) (change : Change := .common 2) : Form :=
  ⟨⟨loan 7 120,[2,3],85⟩,[⟨2,cap⟩,⟨3,120-cap⟩],true,change⟩
def common90 := file (pairForm 90) [line 1 0 3 30,line 3 2 2 90]
def pieces90 := file (pairForm 90) [line 1 0 3 30,line 2 2 2 30,line 3 2 2 60]
def sixty (cap : Nat) := file (pairForm cap) [line 1 0 3 30,line 3 2 2 60]
def noDebtor (cap n : Nat) := file (pairForm cap) [line 3 2 2 n]
def different := file (pairForm 60 .silent) [line 1 0 3 30,line 3 2 2 60]

theorem b1145c :
    read common90.c.form=none ∧ external common90=none ∧
    interpret common90.c.form=some (.overlap 2) ∧
    assess common90=some (.overlap 2,z90) ∧ assess pieces90=some (.overlap 2,z90) ∧
    row pieces90 3 .author=none ∧ row pieces90 2 .whole=some (90,0,2) ∧
    row pieces90 3 .whole=some (0,90,2) ∧ row pieces90 3 .covered=some (0,90,2) ∧
    row (back pieces90 [transfer 1 3 9]) 3 .covered=some (0,72,2) ∧
    row pieces90 3 .covered (.redistribute (fun i => if i=2 then 2 else 3))=some (0,270,5) ∧
    row pieces90 3 .covered .ownExpense=some (0,0,1) ∧
    row pieces90 3 .covered .unspecified=none ∧
    assess (file (pairForm 60) common90.c.bank)=none ∧
    assess (sixty 90)=some (.overlap 2,⟨30,60,30⟩) ∧
    assess (sixty 60)=some (.overlap 2,⟨30,60,0⟩) ∧
    external (sixty 60)=some (.overlap 2,⟨30,60,0⟩) ∧
    row (sixty 90) 3 .covered=none ∧ row (sixty 60) 3 .covered=some (0,60,2) ∧
    row (sixty 60) 3 .whole=none ∧ row (sixty 90) 3 .asPaid=some (0,60,2) ∧
    row (sixty 90) 3 .aboveShare=some (0,30,2) ∧
    assess different=some (.each,⟨30,60,0⟩) ∧ row different 3 .covered=none := by
  repeat' first | apply And.intro | rfl

theorem no_prior :
    assess (noDebtor 90 60)=some (.overlap 2,⟨60,60,30⟩) ∧
    assess (noDebtor 60 60)=some (.overlap 2,⟨60,60,0⟩) ∧
    row (noDebtor 90 60) 3 .covered=none ∧ row (noDebtor 60 60) 3 .covered=some (0,60,2) ∧
    assess (noDebtor 90 90)=some (.overlap 2,⟨30,90,0⟩) ∧
    row (noDebtor 90 90) 3 .covered=some (0,90,2) ∧ row (noDebtor 90 90) 3 .whole=none ∧
    assess (noDebtor 60 90)=none ∧
    splitWire 120 60 90=some (⟨60,60,0⟩,30) := by
  repeat' first | apply And.intro | rfl

def half : Form :=
  ⟨⟨loan 7 100,[2,3],84⟩,[⟨2,50⟩,⟨3,50⟩],true,.common 2⟩
def halfSplit := file half [line 1 0 3 50,line 2 2 2 20,line 3 2 2 30]
def halfWhole := file half [line 1 0 3 50,line 3 2 2 50]

theorem earlier1145c :
    external halfSplit=none ∧ query halfSplit .covered .ordinary 3=none ∧
    query halfWhole .covered .ordinary 3=some (.overlap 2,⟨0,50,0⟩,.proportional,0,50,2) ∧
    answer halfSplit .covered .ordinary 3=query halfWhole .covered .ordinary 3 ∧
    row halfSplit 2 .whole=some (50,0,2) ∧ row halfSplit 3 .whole=some (0,50,2) := by
  repeat' first | apply And.intro | rfl

theorem attacks1145c :
    assess (file (pairForm 90 .silent) [line 1 0 3 30,line 3 2 2 90])=some (.each,z90) ∧
    row (file (pairForm 90 .silent) common90.c.bank) 3 .covered=none ∧
    assess (file (pairForm 90 (.common 8)) common90.c.bank)=none ∧
    assess (file (pairForm 90 .other) common90.c.bank)=none ∧
    assess {common90 with c:={common90.c with signatures:=(sixty 60).c.signatures}}=none ∧
    assess {common90 with force:=some (pairForm 60)}=none ∧
    assess (bankOf (sixty 90) [line 1 0 2 30,line 3 2 2 60])=none ∧
    assess (bankOf pieces90 [line 1 0 3 30,line 2 3 2 30,line 3 2 2 60])=none ∧
    assess (bankOf pieces90 [line 1 0 3 30,line 2 2 2 30,line 3 2 2 61])=none ∧
    assess (file (pairForm 120) [line 3 2 2 120])=none := by
  repeat' first | apply And.intro | rfl



def special : Form := {pairForm 60 .silent with limited:=false}
def combined90 := file special [line 1 0 3 30,line 3 2 2 90] (fun _ => 1)
  (fun id => if id=103 then some [⟨2,60⟩,⟨3,30⟩] else none)
def divided90 := file special [line 1 0 3 30,line 2 2 3 30,line 3 2 2 60]
def moved90 := file special [line 1 0 2 30,line 2 2 2 30,line 3 2 3 60]

theorem internal_terms :
    row divided90 3=some (0,90,2) ∧ Agreement.shared divided90 2=60 ∧
    Agreement.allocate divided90 2 2=some (120,0,2) ∧
    Agreement.allocate divided90 2 3=some (0,60,2) ∧
    Agreement.allocate (back divided90 [transfer 1 3 9]) 2 3=some (0,42,2) ∧
    Agreement.allocate (back divided90 [transfer 1 3 31]) 2 3=none ∧
    Agreement.allocate combined90 2 3=Agreement.allocate divided90 2 3 ∧
    assess moved90=assess divided90 ∧ Agreement.shared moved90 2=30 ∧
    Agreement.allocate moved90 2 2=some (150,0,2) ∧
    Agreement.allocate moved90 2 3=some (0,30,2) ∧
    Agreement.allocate pieces90 2 3=none := by
  repeat' first | apply And.intro | rfl


theorem every_reading1145c :
    assess common90=assess pieces90 ∧
      ∀ v a i, answer common90 v a i=answer pieces90 v a i := by
  have h := ((assess_iff common90 (.overlap 2) z90).mp rfl).1
  have g := ((assess_iff pieces90 (.overlap 2) z90).mp rfl).1
  apply split_invariant (x:=common90) (y:=pieces90) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ h g (by decide)
  refine ⟨[line 1 0 3 30],[],[line 3 2 2 90],[line 2 2 2 30,line 3 2 2 60],rfl,rfl,?_,?_,rfl⟩
  · simp [line];rfl
  · simp [line];rfl

end Dogma.Personal.Team.Book.Account.PaymentRanks.Series.Trials
