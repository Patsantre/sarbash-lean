import Dogma.ConformReview
set_option autoImplicit false
namespace Dogma.Standard.Conform.Tests
open Quality (Event truck)
def question (s : Priority.Finding)
    (build : Nat → List (Demand Event)) : Question Event :=
  ⟨.supply,fun
    | .supply => s
    | .obligation => .resolved ⟨309,2⟩
    | _ => .missing,
    false,fun _ r => build r.measure⟩
def instant (n : Nat) : List (Demand Event) :=
  [⟨.term,fun e => decide (1≤e.act.time.pos)⟩,
   ⟨.law,fun e => decide (e.act.time.pos≤n)⟩,
   ⟨.other,fun e => e.act.time.day==5⟩,
   ⟨.custom,fun e => e.act.time.pos==3⟩]
def place (n : Nat) : Demand Event := ⟨.custom,fun e => e.place==n⟩
def earliest (n : Nat) : Demand Event := ⟨.term,fun e => decide (n≤e.act.time.pos)⟩
def whenDue := question .missing instant
def site := question .missing fun _ => [place 7]
def ambiguous := question .unknown instant
def clash := question (.competing ⟨10,1⟩ ⟨11,2⟩) instant
def shown := [truck 1 true,truck 2 true,truck 3 true]
def judge (t : Question Event) (n : Nat) (r:=true) :=
  assess .jointly [t,site] shown (truck n r)

theorem dates :
    judge whenDue 2=.yes ∧ judge whenDue 0=.no ∧
    judge whenDue 3=.no ∧ judge whenDue 3 false=.no ∧
    judge (question (.resolved ⟨9,3⟩) instant) 3=.yes ∧
    judge ambiguous 3=.unknown ∧ judge clash 3=.conflict ∧
    assess .jointly [whenDue] [] (truck 3 true)=.unknown ∧
    assess .jointly [ambiguous,whenDue] shown (truck 3 true)=.no ∧
    assess .jointly [site,whenDue] shown {truck 2 true with place:=8}=.no ∧
    assess .jointly [] shown (truck 2 true)=.unknown := by
  repeat' first | apply And.intro | rfl

def custom := [place 7,place 8]
def ordinary : Demand Event := ⟨.ordinary,fun e => e.place==8⟩
theorem sources :
    accepts .anyRule custom (truck 2 true)=true ∧
    accepts .bySource custom (truck 2 true)=false ∧
    accepts .bySource [place 7,ordinary] (truck 2 true)=true ∧
    accepts .jointly [place 7,ordinary] (truck 2 true)=false ∧
    accepts .bySource (⟨.other,fun e : Event => e.place==9⟩::custom) (truck 2 true)=false ∧
    feasible .jointly [instant 2,[earliest 3]] shown=[] ∧
    feasible .jointly [instant 2,[earliest 2]] shown=[truck 2 true] := by
  repeat' first | apply And.intro | rfl

theorem impossible (e : Event) :
    ¬(Fits .jointly (instant 2) e ∧ Fits .jointly [earliest 3] e) := by
  rintro ⟨a,b⟩
  have first := obligatory .jointly (instant 2) e (⟨.law,fun e : Event => decide (e.act.time.pos≤2)⟩)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl ((exact ..).mpr a)
  have next := obligatory .jointly [earliest 3] e (earliest 3) (List.mem_cons_self ..) rfl ((exact ..).mpr b)
  have low : 3≤e.act.time.pos := of_decide_eq_true next
  have high : e.act.time.pos≤2 := of_decide_eq_true first
  omega
end Dogma.Standard.Conform.Tests
