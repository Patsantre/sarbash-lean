import Dogma.Venue



set_option autoImplicit false
namespace Dogma.Venue

def IsWarehouse (p : Bool) (c : Case) (xs : List Site) (a : Nat) :=
  ∃ s ∈ xs, Known p c.born s ∧ s.place = a

def Statutory (v : Voice) (p : Bool) (c : Case) (a : Nat) : Prop :=
  match c.category with
  | .immovable n _ => a = n
  | .goods (.deliver n) => a = n
  | .goods (.carriage m _) => m = some a
  | .goods (.short pro xs _) =>
    (pro = true ∧ IsWarehouse p c xs a) ∨
    ((pro = false ∨ ¬∃ y, IsWarehouse p c xs y) ∧ a = c.debtorHome.address)
  | .cash => a = c.creditorHomeAtBirth.address
  | .bank os _ =>
    ∃ b ∈ os, serves v c.claim.creditor b = true ∧ b.site = a
  | .residual => a = c.debtorHome.address

theorem fallback_iff (v : Voice) (p : Bool) (c : Case) (a : Nat) :
    a ∈ fallback v p c ↔ Statutory v p c a := by
  cases h : c.category with
  | immovable _ _ => simp [fallback,Statutory,h]
  | bank _ _ => simp [fallback,Statutory,h,List.mem_map,List.mem_filter,and_assoc]
  | residual | cash => simp [fallback,Statutory,h]
  | goods r =>
    cases r with
    | deliver n => simp [fallback,Statutory,h]
    | carriage n _ => simp [fallback,Statutory,h,in_option]
    | short pro xs _ =>
      have m (y : Nat) : IsWarehouse p c xs y ↔ y ∈ knownSites p c.born xs :=
        (knownSites_iff _ _ _ _).symm
      simp only [fallback,Statutory,h,m,← empty]
      cases pro <;> cases knownSites p c.born xs <;> simp [List.isEmpty]

theorem legal_iff (v : Voice) (m : Choice) (p : Bool) (c : Case) (a : Nat) :
    a ∈ answers v m p c ↔
    isKind c = true ∧ (Contains v c a ∨ ((¬∃ d, Contains v c d) ∧ Statutory v p c a)) ∧
      (m = .all → ∀ b, Contains v c b → b = a) := by
  simp only [answers_iff,Legal,Route,fallback_iff,and_assoc]

def correct (v : Voice) (m : Choice) (p : Bool) (c : Case) (e : Quality.Event) :=
  c.claim.direct e.act && decide (e.place ∈ answers v m p c)

theorem correct_iff (v : Voice) (m : Choice) (p : Bool) (c : Case) (e : Quality.Event) :
    correct v m p c e = true ↔ Qualifies c.claim e.act ∧ Legal v m p c e.place := by
  simp [correct,direct_iff,answers_iff]




def priceOfTrip (v : Voice) (c : Case) (f : Costs.Freight) (rules : List Costs.Allocation) :=
  if f.destination ∈ answers v .all false c then Costs.bill c.claim f rules else []

theorem trip_iff (v : Voice) (c : Case) (f : Costs.Freight) (rules : List Costs.Allocation)
    (person : Person) (n : Nat) :
    (person,n) ∈ priceOfTrip v c f rules ↔ Legal v .all false c f.destination ∧
    Costs.partOf f ∧ n = f.expense ∧
      ((rules = [] ∧ person = c.claim.debtor) ∨ ∃ a ∈ rules, a.person = person) := by
  simp only [priceOfTrip,← answers_iff,← Costs.bill_iff]
  split <;> simp_all

def plain (obj : Object) (cat : Category) : Case :=
  ⟨⟨7,17,5,.agreement,10,20,.doAct,obj,100⟩,⟨2,1⟩,.individual 11,.company 21,{},cat⟩
def land (n doc : Nat) := plain (.thing 6) (.immovable n doc)
def carrier (origin : Option Nat) := plain (.thing 7) (.goods (.carriage origin [40,41]))
def store (known : Nat) : Site := ⟨.storage,31,⟨1,1⟩,some ⟨known,1⟩⟩
def goods (pro : Bool) (xs : List Site) (pickup : Bool) :=
  plain (.thing 7) (.goods (.short pro xs pickup))
def pay := plain (.money 1) .cash
def misc := plain (.work 1) .residual
def setAddress (c : Case) (a : Nat) :=
  {c with pointers:={written:={Standard.nowhere with contract:=if a = 0 then none else some a}}}
def place := answers .quote .all false
def act (a : Nat) : Quality.Event := ⟨⟨5,17,⟨5,1⟩,⟨7,10,20,.thing 6,100⟩⟩,a,false⟩

theorem precedence :
    place (land 31 32) = [31] ∧ place (land 31 41) = [31] ∧
    correct .quote .all false (land 31 32) (act 32) = false ∧
    correct .quote .all false (land 31 32) (act 31) = true ∧
    place {land 31 32 with pointers:={otherTransaction:=some 41}} = [31] ∧
    answers .explanation .all false {land 31 32 with pointers:={otherTransaction:=some 41}} = [41] ∧
    place (setAddress misc 21) = [21] ∧ place misc = [11] ∧
    place {misc with debtorHome:=.company 12} = [12] ∧
    place {misc with pointers:={written:={Standard.nowhere with practice:=some 22}}} = [22] ∧
    inquire .quote .all false [misc,setAddress misc 21] = [11,21] := by decide

theorem routes :
    place (carrier (some 32)) = [32] ∧ place (carrier none) = [] ∧
    place (goods true [store 2] false) = [31] ∧ place (goods true [store 2] true) = [31] ∧
    place (goods true [store 3] false) = [11] ∧
    answers .quote .all true (goods true [store 3] false) = [31] ∧
    place (goods false [store 1] false) = [11] ∧
    place (goods true [{store 1 with existsFrom:=⟨3,1⟩}] false) = [11] ∧
    place (goods true [store 2,{store 1 with place:=33,kind:=.production}] false) = [31,33] ∧
    inquire .quote .all false [goods true [store 1] false,goods true [store 3] false] = [31,11] := by decide

def delivered := plain (.thing 7) (.goods (.deliver 7))

theorem costs :
    place delivered = [7] ∧
    priceOfTrip .quote delivered (Costs.cargo 10) [] = [(10,10)] ∧
    priceOfTrip .quote delivered {Costs.cargo 10 with undertaking:=[]} [] = [] ∧
    priceOfTrip .quote delivered (Costs.cargo 10) [⟨.contract,20⟩] = [(20,10)] ∧
    place pay = [21] ∧ place {pay with creditorHomeAtBirth:=.individual 22} = [22] ∧
    place (setAddress pay 11) = [11] ∧ Costs.choices pay.claim [] = [10] := by decide
end Dogma.Venue
