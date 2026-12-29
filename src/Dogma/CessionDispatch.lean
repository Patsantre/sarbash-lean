import Dogma.CessionReceiptTests
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 20000
namespace Dogma.Cession.Mail.Archive
open Obligations.ClaimTransfer
open Cession.Trials Mail.Trials Cession.Archive

theorem sameFile (n ns xs ps v s) (ok : series n ns xs ps v=some s) :
    Path m xs ∧ (∀ x ∈ xs, x.deal=m.deal ∧ x.key=m.key ∧ x.debtor=m.debtor) ∧
    Many.Distinct (((m::xs).map Move.id) ++ ps.map Entry.id) ∧
    (∀ q ∈ s.base.notices, ∃ x ∈ ns, x.about ∈ m::xs ∧
      (v=.onDispatch → x.about.date.through x.sent=true) ∧ toNote x=q) := by
  obtain ⟨h,b,_⟩ := (projected ..).mp ok
  obtain ⟨k,j,_,w⟩ := (intact ..).mp h
  refine ⟨k,j,w,?_⟩
  rw [b]
  intro q p
  obtain ⟨x,t,_,_,_,e,u,d⟩ := (inclusion v xs ns q).mp p
  exact ⟨_,t,e,fun h => u.resolve_right (by rw [h];decide),d⟩

theorem unrelated (n ns xs ps v x) (e : x ∈ xs)
    (bad : x.deal≠m.deal ∨ x.key≠m.key ∨ x.debtor≠m.debtor) :
    series n ns xs ps v=none := by
  cases g : series n ns xs ps v with
  | none => rfl
  | some r =>
    obtain ⟨a,b,c⟩ := (sameFile _ _ _ _ _ _ g).2.1 x e
    simp [a,b,c] at bad

theorem supports (xs ns q) (h : q ∈ admitted xs ns) :
    ∃ x ∈ ns, x.about ∈ m::xs ∧ x.about.date.through x.sent=true ∧ toNote x=q := by
  obtain ⟨x,k,_,_,_,l,n,p⟩ := (notice_iff ..).mp h
  exact ⟨x,k,l,n,p⟩

def advance (pos : Nat) := {letter m 3 9 pos with sent:=⟨5,0⟩}
def receivedFirst (ns : List Letter) :=
  observe (series 100 ns [] [toRow 30 3 100 9 2] .onReceipt)
def away := {u with deal:=58}

theorem scopes :
    observe (series 100 [] [u])=some (7,3,100,[]) ∧
    observe (series 100 [] [away])=none ∧
    runAt (inbox []) [changeOf m,changeOf away]=none ∧
    observe (series 100 [] [{u with debtor:=9}])=none ∧
    observe (series 100 [] [{u with key:=8}])=none ∧
    observe (series 100 [] [{u with id:=11}])=none ∧
    observe (series 100 [] [{u with date:=m.date}])=none ∧
    observe (series 100 [] [{u with old:=3}])=none ∧
    observe (series 100 [] [v,u])=none ∧
    observe (series 100 [] [u,{v with deal:=58}])=none ∧
    observe (series 100 [] [u] [toRow 12 7 100 9 1])=none ∧
    observe (series 100 [] [u] [{toRow 30 7 100 9 1 with right:=8}])=none ∧
    once [foreignLetter]=some (6,3,0,[]) ∧
    observe (series 100 [x,y] [u] [toRow 30 7 40 9 2])=some (7,7,60,[]) ∧
    runAt (inbox [x,y]) [changeOf m,changeOf u,payAt 30 7 40 9 2]=some (7,7,60,40,0,0) := by
  repeat' first | apply And.intro | rfl

theorem foresight :
    once [advance 1]=some (6,3,0,[]) ∧
    firstPaid [advance 1]=some (6,3,0,0,100,0) ∧
    receivedFirst [advance 1]=some (6,6,100,[]) ∧
    receivedFirst [advance 3]=some (6,6,0,[]) ∧
    once [advance 3]=some (6,3,0,[]) ∧
    receivedFirst [x]=once [x] ∧
    receivedFirst [{advance 1 with reached:=some ⟨5,0⟩}]=some (6,3,0,[]) ∧
    receivedFirst [{x with reached:=some ⟨4,1⟩}]=none ∧
    once [{x with reached:=some ⟨4,1⟩}]=none ∧
    view [advance 1] 3=some [(3,.previous,6,3,[],40,0,60)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Mail.Archive
