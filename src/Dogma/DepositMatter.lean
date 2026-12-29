import Dogma.DepositDirections




set_option autoImplicit false
namespace Dogma.Deposit.Directions.Matter

inductive Kind where
  | general
  | sale (s : Sale)
  | incomplete
  deriving DecidableEq, Repr

def distinctTime (d : Contribution) (xs : Tape) (t : Moment) (s : Sale) :=
  !s.refusal.any (fun e => e.time.through t &&
    (e.time == d.receipt.time || (part xs t).any (fun a => a.time == e.time)))

def Separate (d : Contribution) (xs : Tape) (t : Moment) (s : Sale) :=
  ∀ e, s.refusal = some e → e.time.through t = true →
    e.time ≠ d.receipt.time ∧ ∀ a ∈ part xs t, a.time ≠ e.time

theorem distinctTime_iff (d xs t s) :
    distinctTime d xs t s = true ↔ Separate d xs t s := by
  unfold distinctTime Separate
  cases s.refusal with
  | none => simp [Option.any]
  | some e =>
    have a : ((part xs t).any fun x => x.time == e.time) = false ↔
        ∀ x ∈ part xs t, x.time ≠ e.time := by
      rw [← Bool.not_eq_true]
      simp [List.any_eq_true]
    cases b : e.time.through t <;> simp [Option.any,b,a]

def title : Release → Bool
  | .title _ => true
  | _ => false

theorem title_iff (x : Release) : title x = false ↔ ∀ u, x ≠ .title u := by
  cases x <;> simp [title]



def guard (f : File) (d : Contribution) (xs : Tape) (t : Moment)
    (k : Payee) : Kind → Bool
  | .incomplete => false
  | .general => !(title (release f) && price f.debt.object)
  | .sale s => distinctTime d xs t s && (saleCheck f d xs t s).isSome &&
      (k == .buyer || !left f xs t s)

def Qualified (f : File) (d : Contribution) (xs : Tape) (t : Moment)
    (k : Payee) : Kind → Prop
  | .incomplete => False
  | .general => price f.debt.object = true → ∀ u, release f ≠ .title u
  | .sale s => Separate d xs t s ∧ EventKeys.Unique (currentKeys d xs t s) ∧
      sameSale f s=true ∧ (k=.buyer ∨ left f xs t s=false)

theorem guard_iff (f d xs t k kind p) (ok : Accounted f d xs t p)
    (who : p=.held ∨ p=.out k) :
    guard f d xs t k kind = true ↔ Qualified f d xs t k kind := by
  cases kind with
  | incomplete => simp [guard,Qualified]
  | general => cases p : price f.debt.object <;> simp [guard,Qualified,title_iff,p]
  | sale s =>
    have eq : (saleCheck f d xs t s).isSome=true ↔
        EventKeys.Unique (currentKeys d xs t s) ∧ sameSale f s=true ∧
        (p≠.out .seller ∨ left f xs t s=false) := by
      rw [Option.isSome_iff_exists]
      constructor
      · rintro ⟨q,h⟩
        obtain ⟨a,b,c,e⟩ := (saleCheck_iff ..).mp h
        have w := Option.some.inj (((check_iff ..).mpr ok).symm.trans ((check_iff ..).mpr c))
        exact ⟨a,b,w.symm ▸ e⟩
      · rintro ⟨a,b,e⟩; exact ⟨p,(saleCheck_iff ..).mpr ⟨a,b,ok,e⟩⟩
    simp only [guard,Qualified,Bool.and_eq_true,distinctTime_iff,eq,Bool.or_eq_true]
    constructor
    · rintro ⟨⟨a,b,c,_⟩,l⟩
      exact ⟨a,b,c,by simpa using l⟩
    · rintro ⟨a,b,c,l⟩
      refine ⟨⟨a,b,c,?_⟩,by simpa using l⟩
      rcases l with rfl|e
      · rcases who with rfl|rfl <;> exact Or.inl (by decide)
      · exact Or.inr e

def request (f d xs t r y k kind) :=
  if guard f d xs t k kind then prospect f d xs t r y k else none
def unpaid (f d xs t r y kind) :=
  (remaining f d xs t r y).filter (fun p => guard f d xs t p.1 kind)

theorem request_iff (f d xs t r y k kind a o n q) :
    request f d xs t r y k kind = some (a,o,n,q) ↔
      Qualified f d xs t k kind ∧ prospect f d xs t r y k = some (a,o,n,q) := by
  have h (g : prospect f d xs t r y k = some (a,o,n,q)) :=
    guard_iff f d xs t k kind .held ((prospect_iff ..).mp g).1 (Or.inl rfl)
  unfold request
  split
  · rename_i w
    exact ⟨fun g => ⟨(h g).mp w,g⟩,And.right⟩
  · rename_i w
    exact ⟨fun e => by contradiction,fun ⟨a,g⟩ => False.elim (w ((h g).mpr a))⟩

theorem unpaid_iff (f d xs t r y kind k n) :
    unpaid f d xs t r y kind = some (k,n) ↔
      Qualified f d xs t k kind ∧ remaining f d xs t r y = some (k,n) := by
  have h (g : remaining f d xs t r y = some (k,n)) :=
    guard_iff f d xs t k kind (.out k) ((remaining_iff ..).mp g).1 (Or.inr rfl)
  unfold unpaid
  cases z : remaining f d xs t r y with
  | none => simp [Option.filter]
  | some p =>
    by_cases e : p=(k,n)
    · subst p; simp [Option.filter,h z]
    · cases g : guard f d xs t p.1 kind <;> simp [Option.filter,g,e]

theorem saleIncome (f d xs t r y s k n)
    (ok : unpaid f d xs t r y (.sale s) = some (k,n)) :
    incomeOnSale f d xs t s r y=true ∧ (k=.seller → left f xs t s=false) ∧
    y.paidBuyer+y.paidSeller+n=y.total := by
  obtain ⟨q,h⟩ := (unpaid_iff ..).mp ok
  obtain ⟨_,a,b,c⟩ := q
  obtain ⟨g,u,_,sum⟩ := (remaining_iff ..).mp h
  have leftSide : k=.seller → left f xs t s=false := by
    rintro rfl; exact c.resolve_left (by decide)
  refine ⟨(onSale_iff ..).mpr ⟨.out k,?_,g.1.2.1.1,u⟩,leftSide,sum⟩
  refine (saleCheck_iff ..).mpr ⟨a,b,g,?_⟩
  cases k
  · exact Or.inl (by decide)
  · exact Or.inr (leftSide rfl)

end Dogma.Deposit.Directions.Matter
