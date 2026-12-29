import Dogma.ConditionalStagesEvent





set_option autoImplicit false
namespace Dogma.Conditions.Stages.Control
open Trials

inductive Move where | send | vote
  deriving Repr, DecidableEq

def player : Move → Person
  | .send => b.creditor
  | .vote => b.debtor

def trigger (m : Move) (sign : Bool) : Trigger :=
  match m with
  | .send => .invoice sign
  | .vote => .ballot b.debtor 3 sign

def start : Moment := ⟨1,0⟩
def clause (g : Stage) (c : Change) (m : Move) (sign : Bool) : Clause :=
  ⟨⟨b,g,c,trigger m sign⟩,start,cut⟩

def sealedFile (a : Clause) : File :=
  ⟨a,[(a.debt.debtor,a),(a.debt.creditor,a)],false,false,[],[(a,a.signed),(a,a.last)]⟩

def sample (g c m sign) := sealedFile (clause g c m sign)

def act : Move → Item Incident
  | .send => {issued with time := cut}
  | .vote => {ballot with time := cut}

def breach : Redress.Incident := ⟨b,⟨2,0⟩,.defective⟩

def history (m : Move) (outside : Key) (did : Bool) : History :=
  let background : Item Incident := ⟨1,b.deal,⟨2,1⟩,.external outside⟩
  ⟨record background :: (if did then [record (act m)] else []), [breach], fun _ _ _ => .yes⟩

theorem papers (g c m sign) :
    Agreed (sample g c m sign) ∧ Clear (sample g c m sign) start ∧
      Clear (sample g c m sign) cut := by
  cases m <;> simp [sample, sealedFile, clause, Agreed, Fits, trigger, Clear,
    Mortgage, b, Music.award, monetary, start, cut, Moment.through_iff]

theorem agreement_iff (v g c m sign s) :
    agree v (sample g c m sign) = .admitted s ↔ Cited v c s := by
  rw [agreement]
  obtain ⟨a,k,_⟩ := papers g c m sign
  exact ⟨fun h => h.2.1, fun e => ⟨a,e,k⟩⟩

theorem occurs (g c m sign u did) :
    Realized (clause g c m sign) (history m u did) cut ↔ did = sign := by
  rw [← realization]
  cases m <;> cases g <;> cases did <;> cases sign <;>
    first | exact iff_of_true rfl rfl | exact iff_of_false (by intro h; cases h) (by decide)

theorem experiment (v g c m sign u did s) :
    (evaluate v (sample g c m sign) (history m u did) cut).invoke .both = some s ↔
      Cited v c s ∧ did = sign := by
  rw [both]
  obtain ⟨a,k,l⟩ := papers g c m sign
  exact ⟨fun h => ⟨h.2.1,(occurs ..).mp h.2.2.2.2⟩,
    fun h => ⟨a,h.1,k,l,(occurs ..).mpr h.2⟩⟩

def outcome (g c m sign) (outside : Key) (did : Bool) :=
  (evaluate .quotation (sample g c m sign) (history m outside did) cut).invoke .both
    == some Source.quotation

theorem outcome_iff (g c m sign u did) :
    outcome g c m sign u did = true ↔ Listed c ∧ did = sign := by
  simp [outcome, experiment, Cited]

theorem independent (g c m sign u v did) :
    outcome g c m sign u did = outcome g c m sign v did := by
  have eq (x y : Bool) : x = y ↔ (x = true ↔ y = true) := by cases x <;> cases y <;> decide
  rw [eq, outcome_iff, outcome_iff]



theorem absolute (g c m sign full) (cs : List Key) :
    Influence.classify b (player m) full cs (outcome g c m sign) =
      some (.absolute (player m)) ↔
      full = .yes ∧ cs ≠ [] ∧ Listed c := by
  rw [Influence.absolute]
  have side : player m = b.debtor ∨ player m = b.creditor := by
    cases m
    · exact .inr rfl
    · exact .inl rfl
  have stable : ¬ Influence.Also cs (outcome g c m sign) := by
    rintro ⟨u,_,v,_,d,n⟩
    exact n (independent ..)
  have diff (u) : outcome g c m sign u false ≠ outcome g c m sign u true ↔ Listed c := by
    have eq (x y : Bool) : x = y ↔ (x = true ↔ y = true) := by cases x <;> cases y <;> decide
    rw [Ne, eq, outcome_iff, outcome_iff]
    cases sign <;> simp
  have changes : Influence.Varies cs (outcome g c m sign) ↔ cs ≠ [] ∧ Listed c := by
    cases cs with
    | nil => simp [Influence.Varies]
    | cons x xs =>
      exact ⟨fun ⟨u,_,n⟩ => ⟨by simp, (diff u).mp n⟩,
        fun h => ⟨x,List.mem_cons_self ..,(diff x).mpr h.2⟩⟩
  have parties : b.debtor ≠ b.creditor := by decide
  exact ⟨fun ⟨⟨e,_,_,v⟩,_⟩ => ⟨e,changes.mp v⟩,
    fun ⟨e,h⟩ => ⟨⟨e,parties,side,changes.mpr h⟩,stable⟩⟩

theorem four (g m sign) :
    let controlled := fun c =>
      Influence.classify b (player m) .yes [4,6] (outcome g c m sign) =
        some (.absolute (player m))
    controlled .duty ∧ controlled .use ∧ controlled .alter ∧ controlled .endRight := by
  simp [absolute, Listed]




def onOther (produce : Bool → Bool → Bool) (outside did : Bool) :=
  let f := sealedFile {clause .regular .alter .send true with cause := .other 63}
  let event : Item Fact := ⟨8,b.deal,cut,.recorded (.external 63)⟩
  let h : History := ⟨if produce outside did then [event] else [],[],fun _ _ _ => .yes⟩
  (evaluate .quotation f h cut).invoke .both == some Source.quotation

theorem other_iff (produce u did) : onOther produce u did = produce u did := by
  unfold onOther
  cases produce u did <;> rfl

theorem contrast :
    let grade := fun produce => Influence.classify b b.debtor .yes [false,true] (onOther produce)
    grade (fun _ did => did) = some (.absolute b.debtor) ∧
    grade (fun u did => u && did) = some (.mixed b.debtor) ∧
    grade (fun u _ => u) = some .outside := by
  exact ⟨rfl,rfl,rfl⟩

end Dogma.Conditions.Stages.Control
