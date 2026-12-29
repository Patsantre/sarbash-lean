import Dogma.MercyPart




set_option autoImplicit false
namespace Dogma.Mercy.Milestones

structure Confirmation where
  source : Key
  issuer : Person
  concerns : Key
  pact : Key
  deriving DecidableEq, Repr

inductive Action where
  | formation
  | receipt (d : Delivery)
  | event (x : Confirmation) (verified : Evidence)
  deriving DecidableEq, Repr

structure Terms where
  original : Bond
  agreement : Pact
  threshold : Nat
  deadline : Moment
  extra : List Confirmation
  deriving DecidableEq, Repr

structure Book where
  proposed : Terms
  accepted : Terms
  rights : List Interest
  events : List (Item Action)
  complete : Evidence
  deriving DecidableEq, Repr

def posted (f : Book) (c : Moment) := f.events.filter (fun e => e.time.through c)
def signing (r : Terms) : Item Action :=
  ⟨r.agreement.id,r.original.deal,r.agreement.signed,.formation⟩

def line (r : Terms) (e : Item Action) :=
  match e.what with
  | .formation => false
  | .receipt d => r.original.direct ⟨e.uid,e.deal,e.time,d⟩
  | .event x v => e.deal==r.original.deal && x.concerns==r.original.key &&
    x.pact==r.agreement.id && (v==Evidence.yes || v==Evidence.no)

def Fact (r : Terms) (e : Item Action) :=
  match e.what with
  | .formation => False
  | .receipt d => Qualifies r.original ⟨e.uid,e.deal,e.time,d⟩
  | .event x v => e.deal=r.original.deal ∧ x.concerns=r.original.key ∧
      x.pact=r.agreement.id ∧ (v=Evidence.yes ∨ v=Evidence.no)

theorem line_iff (r e) : line r e=true ↔ Fact r e := by
  cases h : e.what <;> simp [line,Fact,h,direct_iff,and_assoc]

def valid (f : Book) (c : Moment) :=
  let r := f.proposed
  let ys := posted f c
  f.complete==.yes && r.agreement.signed.through c && r.agreement.signed.through r.deadline &&
    r.extra.all (fun x => x.concerns==r.original.key && x.pact==r.agreement.id) &&
    Trace.ordered (signing r::ys) && ys.all (line r)

def Valid (f : Book) (c : Moment) :=
  let r := f.proposed
  f.complete=.yes ∧ r.agreement.signed.through c=true ∧
    r.agreement.signed.through r.deadline=true ∧
    (∀ x ∈ r.extra, x.concerns=r.original.key ∧ x.pact=r.agreement.id) ∧
    Trace.Admissible (signing r::posted f c) ∧
    ∀ e ∈ f.events, e.time.through c=true → Fact r e

theorem posted_iff (f c e) : e ∈ posted f c ↔ e ∈ f.events ∧ e.time.through c=true := by
  simp [posted,List.mem_filter]

theorem valid_iff (f c) : valid f c=true ↔ Valid f c := by
  simp only [valid,Valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,line_iff,
    posted_iff,Trace.ordered_iff,and_assoc,and_imp]

def money : List (Item Action) → List (Item Delivery)
  | [] => []
  | e::es =>
    match e.what with
    | .receipt d => ⟨e.uid,e.deal,e.time,d⟩::money es
    | _ => money es

def amountAt (f : Book) (c t : Moment) :=
  volume f.proposed.original t (money (posted f c))

def reached (f : Book) (c : Moment) (e : Item Action) :=
  e.time.through f.proposed.deadline &&
    decide (f.proposed.threshold≤amountAt f c e.time) &&
    f.proposed.extra.all fun x => (posted f c).any fun row =>
      row.time.through e.time && decide (row.what=.event x .yes)

def Conditions (f : Book) (c t : Moment) :=
  t.through f.proposed.deadline=true ∧
    (∃ n, Received f.proposed.original t (money (posted f c)) n ∧ f.proposed.threshold≤n) ∧
    ∀ x ∈ f.proposed.extra, ∃ row ∈ f.events, row.time.through c=true ∧
      row.time.through t=true ∧ row.what=.event x .yes

theorem reached_iff (f c e) : reached f c e=true ↔ Conditions f c e.time := by
  simp [reached,Conditions,List.all_eq_true,List.any_eq_true,posted_iff,←received_iff,
    amountAt,and_assoc]

def whenDone (f : Book) (c : Moment) :=
  if decide (f.proposed=f.accepted) &&
      agrees .contract f.proposed.agreement f.proposed.original c f.rights then
    (Trace.initial (reached f c) (signing f.proposed::posted f c)).map Item.time
  else none

def Signed (f : Book) (c : Moment) :=
  f.proposed=f.accepted ∧ Agreement .contract f.proposed.agreement f.proposed.original c f.rights

def First (f : Book) (c t : Moment) :=
  Signed f c ∧ (∃ x ∈ signing f.proposed::posted f c, x.time=t) ∧
  Conditions f c t ∧
  ∀ y ∈ signing f.proposed::posted f c, Conditions f c y.time → t.through y.time=true

private theorem ifSome (b : Bool) (a : Option Moment) (t : Moment) :
    (if b then a else none)=some t ↔ b=true ∧ a=some t := by cases b <;> simp

theorem first (f c t) (ok : Valid f c) : whenDone f c=some t ↔ First f c t := by
  have a := ok.2.2.2.2.1
  simp only [whenDone,ifSome,Bool.and_eq_true,decide_eq_true_eq,agreement,
    Option.map_eq_some',Trace.initial_iff,Trace.First,reached_iff]
  change Signed f c ∧ _ ↔ _
  constructor
  · rintro ⟨h,x,⟨_,k,p,least⟩,rfl⟩
    exact ⟨h,⟨x,k,rfl⟩,p,least⟩
  · rintro ⟨h,⟨x,k,rfl⟩,p,least⟩
    exact ⟨h,x,⟨a,k,p,least⟩,rfl⟩
end Dogma.Mercy.Milestones
