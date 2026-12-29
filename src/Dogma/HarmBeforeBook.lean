import Dogma.HarmBeforeExpense





set_option autoImplicit false
namespace Dogma.Guarantee.Harm.Before

inductive History where
  | denied (p : Packet) (notice : Pause.Letter)
  | paid (x : Injury.File) (loss : Key)

def dossier : History → Packet
  | .denied p _ => p
  | .paid x _ => ofFile x

def principalLoss : History → Nat
  | .denied .. => 0
  | .paid x _ => x.money.what.units-x.anyway

def zero : Split := ⟨0,0,0⟩
def add (a b : Split) : Split := ⟨a.bank+b.bank,a.applicant+b.applicant,a.borrowing+b.borrowing⟩


def payment (h : History) (b : Nat) : Option Split :=
  match h with
  | .denied p m => if refused p m && b==0 then some zero else none
  | .paid x _ =>
    if filed (ofFile x) && x.charge.isNone && Review.Numbered.allPapers (Injury.packet x) x.f
    then Injury.award x b else none

def Paid (x : Injury.File) (b : Nat) (z : Split) :=
  filed (ofFile x)=true ∧ x.charge=none ∧
  (∀ a ∈ x.f.main.annexes, a.conforms=some true ∧
    Review.Numbered.Record (Injury.packet x) .demand x.f a.kind) ∧
  Injury.sent x=true ∧ (∃ a ∈ x.findings, Injury.reason x a=true) ∧
  x.anyway≤x.money.what.units ∧
  ∃ m, Injury.coverage x=some (m,0) ∧
    complete x.known x.money.what.units (x.money.what.units-x.anyway) m b=true ∧
    z=⟨x.money.what.units-x.anyway-b,b,0⟩

theorem no_finance (x m c) (r : x.charge=none) (v : Injury.coverage x=some (m,c)) :
    c=0 := by
  cases u : x.back <;> simp [Injury.coverage,r,u] at v
  · exact v.2.symm
  · exact v.2.2.symm

theorem paid_iff (x k b z) : payment (.paid x k) b=some z ↔ Paid x b z := by
  have no : x.charge.isNone=true ↔ x.charge=none := by cases x.charge <;> simp
  simp only [payment,Paid,← Review.Numbered.all_iff,← no]
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    simp only [h.1.1,h.1.2,h.2,true_and,Injury.apply_iff]
    constructor
    · rintro ⟨m,c,v,s,r,t,w,y⟩
      have fee := no_finance x m c (no.mp h.1.2) v
      subst c
      have cause := (Injury.sources x).mpr r
      rw [payable] at y
      split at y
      · simp [cause,Injury.loss] at y
        exact ⟨s,r,t,m,v,w,y.symm⟩
      · cases y
    · rintro ⟨s,r,t,m,v,w,rfl⟩
      refine ⟨m,0,v,s,r,t,w,?_⟩
      obtain ⟨a,d,f,_⟩ := transferable _ _ _ _ _ w
      have size := ((complete_iff ..).mp w).1
      have poss : possible (Injury.loss x m b 0) := by
        simp only [possible,Injury.loss]
        omega
      rw [payable,if_pos poss]
      simp [(Injury.sources x).mpr r,Injury.loss]
  · next h =>
    simp only [Bool.and_eq_true] at h
    constructor
    · intro v
      cases v
    · rintro ⟨a,b,c,_⟩
      exact (h ⟨⟨a,b⟩,c⟩).elim

def PaymentFacts (h : History) (b : Nat) (z : Split) :=
  match h with
  | .denied p m => refused p m=true ∧ b=0 ∧ z=zero
  | .paid x _ => Paid x b z

theorem payment_iff (h b z) : payment h b=some z ↔ PaymentFacts h b z := by
  cases h with
  | denied p m => simp [payment,PaymentFacts,and_assoc,eq_comm (a:=zero)]
  | paid x k => exact paid_iff x k b z

theorem payment_once (h b z) (r : PaymentFacts h b z) :
    z.bank+z.applicant=principalLoss h ∧ z.borrowing=0 := by
  cases h with
  | denied p m => rw [r.2.2]; exact ⟨rfl,rfl⟩
  | paid x k =>
    obtain ⟨_,_,_,_,_,_,m,_,w,rfl⟩ := r
    have t := (transferable _ _ _ _ _ w).2.1
    simp [principalLoss]
    omega



theorem whole_payment (x k b z m) (v : payment (.paid x k) b=some z)
    (a : x.anyway=0) (u : Injury.coverage x=some (m,0)) :
    b=m ∧ z=⟨x.money.what.units-m,m,0⟩ := by
  obtain ⟨_,_,_,_,_,_,j,w,q,rfl⟩ := (paid_iff ..).mp v
  have eq : j=m := (Prod.mk.inj (Option.some.inj (w.symm.trans u))).1
  subst j
  obtain ⟨d,_,f,_⟩ := transferable _ _ _ _ _ q
  have e : b=m := by omega
  simp [a,e]

def aggregate (p : Packet) : List Expense → Option Split
  | [] => some zero
  | e::es => do
    let a ← award p e
    let b ← aggregate p es
    return add a b

inductive Aggregate (p : Packet) : List Expense → Split → Prop
  | nil : Aggregate p [] zero
  | cons {e es a b} : Entitled p e a → Aggregate p es b → Aggregate p (e::es) (add a b)

theorem aggregate_iff (p es z) : aggregate p es=some z ↔ Aggregate p es z := by
  constructor
  · induction es generalizing z with
    | nil =>
      intro h
      exact Option.some.inj h ▸ Aggregate.nil
    | cons e es ih =>
      intro h
      obtain ⟨a,v,g⟩ := Option.bind_eq_some.mp h
      obtain ⟨b,u,d⟩ := Option.bind_eq_some.mp g
      have eq : add a b=z := Option.some.inj d
      rw [← eq]
      exact .cons ((award_iff ..).mp v) (ih b u)
  · intro h
    induction h with
    | nil => rfl
    | cons v _ ih => simp [aggregate,(award_iff ..).mpr v,ih]

def prior : List Expense → Nat
  | [] => 0
  | e::es => e.priorBank+e.priorPrincipal+prior es

def damage (p : Packet) (es : List Expense) :=
  Dogma.Injury.Value.total (es.map (specific p))

def actual (es : List Expense) := Dogma.Injury.Value.total (es.map real)

theorem aggregate_once (p es z) (r : Aggregate p es z) :
    z.bank+z.applicant+prior es=damage p es ∧ damage p es≤actual es ∧ z.borrowing=0 := by
  induction r with
  | nil => exact ⟨rfl,Nat.le_refl _,rfl⟩
  | @cons e es a b h _ ih =>
    have n := (once _ _ _ ((award_iff ..).mpr h)).1
    rw [establish,if_pos ((recorded_iff ..).mpr h.1)] at n
    have eq := Option.some.inj n
    have br := h.2.2.1
    have bound := real_bound p e
    simp only [damage,actual,prior,List.map,Dogma.Injury.Value.total,add] at ih ⊢
    unfold ceiling at eq bound
    omega

def events : List Expense → List Key
  | [] => []
  | e::es => e.outlay.event :: (EventKeys.opt e.shift ++ events es)

def operations : History → List Key
  | .denied p _ => [p.f.main.demand]
  | .paid x _ => x.f.main.demand :: x.money.uid :: EventKeys.opt x.back

def losses (h : History) (es : List Expense) :=
  match h with
  | .denied .. => es.map Expense.loss
  | .paid _ k => k :: es.map Expense.loss

def separate (h : History) (es : List Expense) :=
  Many.distinct (losses h es) && EventKeys.distinct (operations h ++ events es)

def run (h : History) (b : Nat) (es : List Expense) : Option Split := do
  if separate h es then
    let z ← payment h b
    let u ← aggregate (dossier h) es
    return add z u
  else none

def Outcome (h : History) (b : Nat) (es : List Expense) (z : Split) :=
  Many.Distinct (losses h es) ∧ EventKeys.Unique (operations h ++ events es) ∧
  ∃ a c, PaymentFacts h b a ∧ Aggregate (dossier h) es c ∧ z=add a c

theorem run_iff (h b es z) : run h b es=some z ↔ Outcome h b es z := by
  unfold Outcome
  simp only [← Many.distinct_iff,← EventKeys.distinct_iff,← payment_iff,← aggregate_iff]
  cases i : payment h b <;> cases j : aggregate (dossier h) es <;>
    simp [run,separate,i,j,and_assoc,eq_comm (a:=z)]

theorem unique_losses (h b es z) (r : run h b es=some z) :
    Many.Distinct (es.map Expense.loss) := by
  have a := ((run_iff ..).mp r).1
  cases h with
  | denied => exact a
  | paid => cases a; assumption

theorem one_loss (h b es z) (r : run h b es=some z) (e f : Expense)
    (i : e ∈ es) (j : f ∈ es) (k : e.loss=f.loss) : e=f := by
  have u := unique_losses _ _ _ _ r
  clear r
  induction es with
  | nil => cases i
  | cons x xs ih =>
    cases u with
    | cons no tail =>
      rcases List.mem_cons.mp i with a|a <;> rcases List.mem_cons.mp j with c|c
      · exact a.trans c.symm
      · subst x
        exact (no (List.mem_map.mpr ⟨f,c,k.symm⟩)).elim
      · subst x
        exact (no (List.mem_map.mpr ⟨e,a,k⟩)).elim
      · exact ih a c tail

theorem lines (p es z) (r : Aggregate p es z) (e) (m : e ∈ es) :
    ∃ a, Entitled p e a := by
  induction r with
  | nil => cases m
  | cons h _ ih =>
    rcases List.mem_cons.mp m with k|k
    · subst e
      exact ⟨_,h⟩
    · exact ih k



theorem costs (h b es z) (r : run h b es=some z) :
    Dogma.Injury.Value.cost (es.map real) (dossier h).cut=some (actual es) ∧
    Dogma.Injury.Value.cost (es.map (specific (dossier h))) (dossier h).cut=
      some (damage (dossier h) es) := by
  have u := unique_losses _ _ _ _ r
  obtain ⟨_,_,_,_,_,g,_⟩ := (run_iff ..).mp r
  have time (e) (m : e ∈ es) : e.outlay.known.through (dossier h).cut=true := by
    obtain ⟨_,v⟩ := lines _ _ _ g e m
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,d,_⟩ := v.1
    exact d
  constructor <;> apply (Dogma.Injury.Value.cost_iff ..).mpr <;>
    refine ⟨?_,?_,(Dogma.Injury.Value.counted ..).mpr rfl⟩
  · rw [List.map_map]; exact u
  · intro l ml
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp ml
    exact time e m
  · rw [List.map_map]; exact u
  · intro l ml
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp ml
    exact time e m

theorem balance (h b es z) (r : run h b es=some z) :
    z.bank+z.applicant+prior es=principalLoss h+damage (dossier h) es ∧
    damage (dossier h) es≤actual es ∧ z.borrowing=0 := by
  obtain ⟨_,_,a,c,v,g,rfl⟩ := (run_iff ..).mp r
  have w := payment_once h b a v
  have d := aggregate_once _ _ _ g
  simp only [add]
  omega

end Dogma.Guarantee.Harm.Before
