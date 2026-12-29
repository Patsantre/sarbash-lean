import Dogma.AssumptionWills



set_option autoImplicit false
namespace Dogma.Assumption.Inbox

def concerns (a : Pact) (signed t : Moment) (l : Letter) :=
  l.ref==a.ref && (l.sender==a.ref.original || l.sender==a.ref.incoming) &&
  l.recipient==a.ref.creditor && signed.through l.sent && l.sent.through t

def Relevant (a : Pact) (signed t : Moment) (l : Letter) :=
  l.ref=a.ref ∧ (l.sender=a.ref.original ∨ l.sender=a.ref.incoming) ∧
    l.recipient=a.ref.creditor ∧ signed.through l.sent=true ∧ l.sent.through t=true

theorem relevant_iff (a s t l) : concerns a s t l=true ↔ Relevant a s t l := by
  simp [concerns,Relevant,and_assoc]

def unresolved (a : Pact) (s t seen : Moment) (l : Letter) :=
  concerns a s t l && !l.established.through seen

def coherent (a : Pact) (s t seen : Moment) (l : Letter) :=
  !(concerns a s t l && l.established.through seen) ||
    (l.sent.through l.established && match l.delivered with
      | none => true
      | some d => l.sent.through d && d.through l.established)

def dates (a s t seen) (xs : List Letter) := xs.filterMap (arrival a s t seen)

def Received (a s t seen) (xs : List Letter) (d : Moment) :=
  ∃ l ∈ xs, Relevant a s t l ∧ l.established.through seen=true ∧ l.delivered=some d ∧
    l.sent.through d=true ∧ d.through l.established=true ∧ d.through t=true

theorem delivered (a s t seen xs d) : d ∈ dates a s t seen xs ↔
    ∃ l ∈ xs, arrival a s t seen l=some d := by
  induction xs with
  | nil => simp [dates,List.filterMap]
  | cons l xs ih =>
    cases h : arrival a s t seen l <;> simp [dates,h,List.filterMap] at ih ⊢ <;> simp [ih,eq_comm]

theorem dates_iff (a s t seen xs d) : d ∈ dates a s t seen xs ↔ Received a s t seen xs d := by
  simp only [delivered,letter_iff,Received,Relevant]
  constructor
  · rintro ⟨l,m,⟨f,x,y,z,k⟩,e,g,h,n⟩
    have w : l.sent.through t=true := by
      simp only [Moment.through_iff] at g n ⊢;omega
    exact ⟨l,m,⟨f,x,y,z,w⟩,k,e,g,h,n⟩
  · rintro ⟨l,m,⟨f,x,y,z,_⟩,k,e,g,h,n⟩
    exact ⟨l,m,⟨f,x,y,z,k⟩,e,g,h,n⟩

def decideDelivery (a : Pact) (s t seen : Moment) (xs : List Letter) : Progress :=
  if !t.through seen || !xs.all (coherent a s t seen) then .impossibleDates else
  let pending := xs.filter (unresolved a s t seen)
  match Offset.Cut.earliest (dates a s t seen xs) with
  | none => if pending.isEmpty then .wait else .unknown
  | some d => if pending.all (fun l => d.through l.sent) then .changed d else .unknown

def First (a s t seen) (xs : List Letter) (d : Moment) :=
  t.through seen=true ∧ (∀ l ∈ xs, coherent a s t seen l=true) ∧
    Received a s t seen xs d ∧ (∀ k, Received a s t seen xs k → d.through k=true) ∧
    ∀ l ∈ xs, Relevant a s t l → l.established.through seen=false → d.through l.sent=true

theorem changed_iff (a s t seen xs d) :
    decideDelivery a s t seen xs=.changed d ↔ First a s t seen xs d := by
  have e : First a s t seen xs d ↔ (t.through seen && xs.all (coherent a s t seen))=true ∧
      Offset.Cut.earliest (dates a s t seen xs)=some d ∧
      (xs.filter (unresolved a s t seen)).all (fun l => d.through l.sent)=true := by
    simp [First,Offset.Cut.first,List.all_eq_true,dates_iff,List.mem_filter,unresolved,relevant_iff,and_assoc]
  rw [e]
  unfold decideDelivery
  dsimp only
  cases p : t.through seen <;> cases q : xs.all (coherent a s t seen) <;> simp [p,q]
  cases k : Offset.Cut.earliest (dates a s t seen xs) with
  | none => simp only; split <;> simp
  | some x =>
    by_cases w : x=d
    · subst x; simp
    · simp only; split <;> simp [w]

open Obligations.DebtAssumption Cession.Archive
abbrev Mandate := Advance Key Person

def valid (a : Pact) (s : Moment) (g : Mandate) :=
  g.source==a.ref.contract && g.debt==a.ref.debt && g.creditor==a.ref.creditor &&
  g.original==a.ref.original && g.effective.before (clock s) &&
  !g.through.any (fun k => k.before (clock s)) &&
  !g.eligible.any (fun ps => !decide (a.ref.incoming ∈ ps)) && g.contractuallyBinding

theorem valid_iff (a s g) : valid a s g=true ↔
    g.source=a.ref.contract ∧ g.debt=a.ref.debt ∧ g.creditor=a.ref.creditor ∧
    g.original=a.ref.original ∧ g.effective.before (clock s)=true ∧
    (∀ k, g.through=some k → k.before (clock s)=false) ∧
    (∀ ps, g.eligible=some ps → a.ref.incoming ∈ ps) ∧ g.contractuallyBinding=true := by
  cases h : g.through <;> cases k : g.eligible <;> simp [valid,h,k,Option.any,and_assoc]

inductive Consent where
  | missing | unknown | bound (g : Mandate) (withdrawals : List (Withdrawal Key Person))

def fromSign (a : Pact) (s t seen : Moment) (c : Consent) (xs : List Letter) :=
  match c with
  | .missing => Progress.void
  | .unknown => .unknown
  | .bound g _ => if valid a s g then decideDelivery a s t seen xs else .unknown

def answer (a : Pact) (es : List Wills.Entry) (t seen : Moment) (c : Consent) (xs : List Letter) :=
  if a.signers==.debtors && a.clause==.ordinary && a.notBefore.isNone && t.through seen then
    (Wills.formed .originalParties a es t).map (fun s => fromSign a s t seen c xs)
  else none

def Open (a : Pact) (es : List Wills.Entry) (t seen s : Moment) :=
  a.signers=.debtors ∧ a.clause=.ordinary ∧ a.notBefore=none ∧ t.through seen=true ∧
  Wills.formed .originalParties a es t=some s

theorem call_iff (a es t seen c xs z) : answer a es t seen c xs=some z ↔
    ∃ s, Open a es t seen s ∧ fromSign a s t seen c xs=z := by
  cases k : Wills.formed .originalParties a es t <;>
    simp [answer,Open,k,Option.map,and_assoc,Option.isNone_iff_eq_none]

theorem effect_iff (a es t seen c xs d) :
    answer a es t seen c xs=some (.changed d) ↔
    ∃ s, Open a es t seen s ∧ (∃ g ws, c=.bound g ws ∧ valid a s g=true) ∧ First a s t seen xs d := by
  rw [call_iff]
  apply exists_congr; intro s
  cases c <;> simp [fromSign]
  rename_i g _
  cases k : valid a s g <;> simp [k,changed_iff]

theorem irrevocable (a es t seen g ws xs) :
    answer a es t seen (.bound g ws) xs=answer a es t seen (.bound g []) xs := rfl

theorem void_iff (a es t seen c xs) : answer a es t seen c xs=some .void ↔
    (∃ s, Open a es t seen s) ∧ c=.missing := by
  have v (s) : fromSign a s t seen c xs=.void ↔ c=.missing := by
    cases c <;> simp [fromSign]
    unfold decideDelivery
    repeat' first | split | simp | contradiction
  simp only [call_iff,v,exists_and_right]

end Dogma.Assumption.Inbox
