import Dogma.GuaranteeDeskNotice



set_option autoImplicit false
namespace Dogma.Guarantee.Desk.Apart
open Pause (Reason Force)

def single (x : Case) :=
  (policy x).supplements==.together && x.closed==.yes && (main x).inventoryKnown &&
    (request x).additions.all (Review.Principal.chronology x.cut)

def ready (x : Case) := resolved x || single x

theorem ready_iff (x) : ready x=true ↔ resolved x=true ∨
    (policy x).supplements=.together ∧ x.closed=.yes ∧ (main x).inventoryKnown=true ∧
    ∀ p ∈ (request x).additions, Review.Principal.chronology x.cut p=true := by
  simp [ready,single,List.all_eq_true,and_assoc]

theorem onlyMain (x) (s : single x=true) :
    packets x=[main x] ∧ papers x=(main x).annexes ∧ lastDay x=(receipt x).day := by
  have a := (show (policy x).supplements=.together from by
    simp [single] at s
    exact s.1.1.1)
  exact ⟨by simp [packets,extra,a],apart x a,by simp [lastDay,extra,a]⟩

def amountWrong (x : Case) :=
  decide ((request x).requested=0 ∨ x.file.face<(request x).requested)

theorem wrong (x) (bad : amountWrong x=true) : matched x=false := by
  have e : (combined x).requested=(request x).requested := rfl
  simp only [amountWrong,decide_eq_true_eq] at bad
  rcases bad with z|b
  · simp [matched,e,z]
  · simp [matched,e,Nat.not_le_of_lt b]

def inspect (x : Case) (r : Reason) : Check :=
  if ready x then
    match r with
    | .request => some (matched x)
    | .annex => audit x
    | .late => onTime x
  else if x.closed==.yes && r==.request && amountWrong x then some false
  else checks x r

def answer (x : Case) (r : Reason) : Check := if entry x then inspect x r else none
def defects (x : Case) := all.filter (fun r => answer x r==some false)
def refuse (x : Case) (v : Force) := v==.command && !(defects x).isEmpty

theorem fault (x r) : r ∈ defects x ↔ entry x=true ∧ inspect x r=some false := by
  cases h : entry x <;> simp [defects,List.mem_filter,every,answer,h]

theorem must (x v) : refuse x v=true ↔ v=.command ∧ entry x=true ∧
    ∃ r, inspect x r=some false := by
  have p : (!(defects x).isEmpty)=true ↔ ∃ r, r ∈ defects x := by
    cases defects x with
    | nil => simp [List.isEmpty]
    | cons r rs => exact ⟨fun _ => ⟨r,by simp⟩,fun _ => rfl⟩
  rw [refuse,Bool.and_eq_true,p]
  simp only [beq_iff_eq,fault,← exists_and_left]

theorem amount (x) (e : entry x=true) (c : x.closed=.yes) (b : amountWrong x=true) :
    answer x .request=some false ∧ .request ∈ defects x ∧ refuse x .command=true := by
  have a : inspect x .request=some false := by
    simp [inspect,wrong x b,c,b]
  exact ⟨by simp [answer,e,a],(fault ..).mpr ⟨e,a⟩,(must ..).mpr ⟨rfl,e,_,a⟩⟩

theorem paperFault (x) (e : entry x=true) (s : single x=true) (a : audit x=some false) :
    answer x .annex=some false ∧ .annex ∈ defects x ∧ refuse x .command=true := by
  have f : inspect x .annex=some false := by simp [inspect,ready,s,a]
  exact ⟨by simp [answer,e,f],(fault ..).mpr ⟨e,f⟩,(must ..).mpr ⟨rfl,e,_,f⟩⟩

theorem same (x) (h : resolved x=true) (r v) : answer x r=Desk.answer x r ∧
    defects x=Desk.defects x ∧ refuse x v=Desk.refuse x v := by
  have eq (u) : answer x u=Desk.answer x u := by
    cases u <;> simp [answer,Desk.answer,inspect,checks,ready,h]
  have d : defects x=Desk.defects x := by simp [defects,Desk.defects,eq]
  exact ⟨eq r,d,by rw [refuse,Desk.refuse,d]⟩

end Dogma.Guarantee.Desk.Apart
