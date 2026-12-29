import Dogma.TripExpense


set_option autoImplicit false
namespace Dogma.Venue.Increase.Travel
open Journey (Trip)

def pages (ds : List Record) (i : Key) (t : Moment) :=
  ds.filter (fun d => d.account.uid==i && d.account.time.through t)
def booked (ds : List Record) (i : Key) (t : Moment) :=
  match pages ds i t with
  | [] => none
  | d::xs => if xs.all (· == d) then some d else none

theorem page (ds i t d) : d∈pages ds i t ↔
    d∈ds ∧ d.account.uid=i ∧ d.account.time.through t=true := by
  simp [pages,List.mem_filter]

theorem booked_iff (ds i t d) : booked ds i t=some d ↔
    d∈pages ds i t ∧ ∀ r∈pages ds i t,r=d := by
  cases g : pages ds i t with
  | nil => simp [booked,g]
  | cons p xs =>
    simp only [booked,g,List.all_eq_true,beq_iff_eq,List.forall_mem_cons]
    split
    · next h =>
      rw [Option.some.injEq]
      exact ⟨fun e => ⟨e ▸ List.mem_cons_self _ _,e,fun r j => (h r j).trans e⟩,
        fun v => v.2.1⟩
    · next h =>
      constructor
      · intro j;cases j
      · rintro ⟨_,rfl,v⟩
        exact False.elim (h v)

def audit (ds : List Record) (i : Key) (t : Moment) (x : Trip) (ys : List (Item Refund)) :=
  (booked ds i t).bind (fun d => outstanding d t x ys)

theorem audited (ds i t x ys n) : audit ds i t x ys=some n ↔
    ∃ d∈pages ds i t, (∀ r∈pages ds i t,r=d) ∧
      Covers d t x ys ∧ rest d.account t ys=some n := by
  simp only [audit,Option.bind_eq_some,booked_iff,attributed,and_assoc]

theorem unambiguous (ds i t x ys n y m)
    (a : audit ds i t x ys=some n) (b : audit ds i t y ys=some m) : x=y ∧ n=m := by
  obtain ⟨d,k,p⟩ := (Option.bind_eq_some ..).mp a
  obtain ⟨d',k',p'⟩ := (Option.bind_eq_some ..).mp b
  have e := Option.some.inj (k.symm.trans k')
  subst d'
  have q := uniqueTrip _ _ _ _ _ _ _ _ _ p p'
  subst y
  exact ⟨rfl,Option.some.inj (p.symm.trans p')⟩

theorem conflict (ds i t a b) (u : a∈pages ds i t) (v : b∈pages ds i t)
    (ne : a.basedOn≠b.basedOn) (x ys) :
    audit ds i t x ys=none := by
  cases k : audit ds i t x ys with
  | none => rfl
  | some n =>
    obtain ⟨_,_,all,_⟩ := (audited ..).mp k
    exact False.elim (ne (congrArg Record.basedOn ((all _ u).trans (all _ v).symm)))

theorem later (ds i t) (d : Record) (x ys) (h : d.account.time.through t=false) :
    audit (d::ds) i t x ys=audit ds i t x ys := by
  simp [audit,booked,pages,List.filter,h]
end Dogma.Venue.Increase.Travel
