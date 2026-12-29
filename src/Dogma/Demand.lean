import Dogma.Passive
import Dogma.ElectionCases
set_option autoImplicit false
namespace Dogma.Plural.Passive
def report (b : Debt) (t : Moment) (es : List Step) :=
  if ready b && Trace.ordered es then some (process b (start b) (Trace.snapshot es b.file.deal t))
  else none

def request (b : Debt) (t : Moment) (es : List Step) (ps : List Person) (n : Nat) :=
  (report b t es).map (fun z => demand b z.due ps n)

def Requirement (b : Debt) (t : Moment) (es : List Step) (ps : List Person) (n : Nat) :=
  Trace.Admissible es ∧ Available b (b.file.face - received b (Trace.snapshot es b.file.deal t)) ps n

theorem request_iff (b : Debt) (t : Moment) (es : List Step) (ps : List Person) (n : Nat) :
    request b t es ps n = some true ↔ Requirement b t es ps n := by
  simp only [request,report,Requirement]
  split
  · next h =>
      have ok := (Trace.ordered_iff _).mp (Bool.and_eq_true _ _ |>.mp h).2
      simp [demand_iff,(never_more b (Trace.snapshot es b.file.deal t)).2,ok]
  · next h =>
      simp
      intro tr q; exact h (by simp [ready_iff,q.1,Trace.ordered_iff,tr])

theorem after_payment (b : Debt) (es : List Step) (p n : Nat) (h : Ready b)
    (m : p ∈ b.file.group.payers.ids) :
    demand b (process b (start b) es).due [p] n = true ↔
      0 < n ∧ received b es + n ≤ b.file.face := by
  rw [every b _ p n h m,(never_more b es).2]; omega

theorem mere_demand (b : Debt) (z : Book) (e : Step) (k q n : Nat) (ps : List Person)
    (h : e.what.act = .demand k ps n ∨ e.what.act = .judgment q n) :
    applyOne b z e = z := by
  rcases h with h|h <;> simp [applyOne,event,h]

def measure (b : Debt) (z : Book) (e : Step) : Option Bool :=
  if e.deal == b.file.deal && e.what.which == b.file.key then
    match e.what.act with
    | .demand k ps n => some (b.file.group.holders.member k && demand b z.due ps n)
    | _ => none
  else none

def inspect (b : Debt) (z : Book) : List Step → List (Key × Bool)
  | [] => []
  | e::es =>
    let tail := inspect b (applyOne b z e) es
    match measure b z e with
    | some v => (e.uid,v)::tail
    | none => tail

theorem inspect_iff (b : Debt) (z : Book) (es : List Step) (id : Key) (v : Bool) :
    (id,v) ∈ inspect b z es ↔ ∃ l e r, es = l ++ e::r ∧ e.uid = id ∧
      measure b (process b z l) e = some v := by
  induction es generalizing z with
  | nil =>
    simp only [inspect,List.not_mem_nil,false_iff]
    rintro ⟨l,e,r,h,_⟩; cases l <;> contradiction
  | cons a es ih =>
    have cons : (id,v) ∈ inspect b z (a::es) ↔
        (a.uid = id ∧ measure b z a = some v) ∨ (id,v) ∈ inspect b (applyOne b z a) es := by
      rw [inspect]; dsimp only
      cases measure b z a <;> simp [eq_comm (a:=id),eq_comm (a:=v)]
    rw [cons,ih]
    constructor
    · rintro (⟨x,y⟩|⟨l,e,r,h,u,w⟩)
      · exact ⟨[],a,es,rfl,x,y⟩
      · exact ⟨a::l,e,r,by simp [h],u,w⟩
    · rintro ⟨l,e,r,h,u,w⟩
      cases l with
      | nil => cases h; exact Or.inl ⟨u,w⟩
      | cons c l =>
        have eq := List.cons.inj h
        rw [←eq.1] at w
        exact Or.inr ⟨l,e,r,eq.2,u,w⟩

def possibleDivision (b : Debt) (r : Nat) (xs : Table) :=
  demand b r (xs.map Prod.fst) (sum xs) && xs.all (fun x => decide (0 < x.2))

theorem proportion (b : Debt) (r : Nat) (xs : Table) :
    possibleDivision b r xs = true ↔ Available b r (xs.map Prod.fst) (sum xs) ∧
      ∀ x ∈ xs, 0 < x.2 := by
  simp [possibleDivision,demand_iff,List.all_eq_true]

end Dogma.Plural.Passive
