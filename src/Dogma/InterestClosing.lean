import Dogma.InterestLastDay



set_option autoImplicit false
namespace Dogma.Overdue.Period.Closing

def part (b : Bond) (s : Moment) (e : Item Delivery) :=
  if e.time.through s=true ∧ b.direct e=true then e.what.units else 0

def scan (b : Bond) (s : Moment) (d : Nat) : List (Item Delivery) → Option (Item Delivery)
  | [] => none
  | e::es => if d≤part b s e then some e else scan b s (d-part b s e) es

def before (b : Bond) (p : Moment) : List (Item Delivery) → Nat
  | [] => 0
  | e::es => (if e.time.earlier p=true ∧ b.direct e=true then e.what.units else 0) + before b p es

theorem complete (b s d xs) (pos : 0<d) :
    (∃ e, scan b s d xs=some e) ↔ d≤volume b s xs := by
  induction xs generalizing d with
  | nil => simp [scan,volume];omega
  | cons e es ih =>
    change _ ↔ d≤part b s e+volume b s es
    rw [scan]
    split
    · exact ⟨fun _ => by omega,fun _ => ⟨_,rfl⟩⟩
    rw [ih _ (by omega)]
    omega

theorem future (b p xs) (h : ∀ e ∈ xs, p.earlier e.time=true) :
    before b p xs=0 := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have m := (Moment.before_iff ..).mp (h e (by simp))
    have k : e.time.earlier p≠true := by simp only [Ne,Moment.before_iff];omega
    simp [before,k,ih (fun a ha => h a (by simp [ha]))]

theorem transition (b s d xs e) (a : Trace.Admissible xs) (pos : 0<d)
    (h : scan b s d xs=some e) :
    e ∈ xs ∧ e.time.through s=true ∧ Qualifies b e ∧
    before b e.time xs<d ∧ d≤volume b e.time xs := by
  induction a generalizing d with
  | nil => cases h
  | cons v vs _ sep ih =>
    rw [scan] at h
    split at h
    · next z =>
      have eq : v=e := Option.some.inj h
      subst e
      have g : v.time.through s=true ∧ b.direct v=true := by
        unfold part at z
        split at z
        · assumption
        omega
      have past : before b v.time vs=0 := future b v.time vs
        (fun y m => (Moment.before_iff ..).mpr (sep y m).2)
      have k : v.time.earlier v.time≠true := by simp [Moment.before_iff]
      have q : v.time.through v.time=true := by simp [Moment.through_iff]
      have z' : d≤v.what.units := by simpa [part,g] using z
      refine ⟨List.mem_cons_self ..,g.1,(direct_iff ..).mp g.2,?_,?_⟩
      · simp [before,past,k,pos]
      simp [volume,g.2,q]
      omega
    · next z =>
      obtain ⟨m,q,r,o,n⟩ := ih _ (by omega) h
      have j : v.time.earlier e.time=true := (Moment.before_iff ..).mpr (sep e m).2
      have k : v.time.through e.time=true := by
        have u := (sep e m).2
        rw [Moment.through_iff];omega
      have l : v.time.through s=true := by
        rw [Moment.through_iff] at k q ⊢;omega
      refine ⟨List.mem_cons_of_mem _ m,q,r,?_,?_⟩ <;>
        simp only [part,l,true_and,volume,before,k,j] at o n z ⊢ <;> omega

theorem yesterday (b p xs) :
    volume b ⟨p.day,0⟩ (xs.filter fun e => decide (e.time.day<p.day))≤before b p xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a es ih =>
    by_cases v : a.time.day<p.day
    · have w : a.time.earlier p=true := (Moment.before_iff ..).mpr (Or.inl v)
      have g : a.time.through ⟨p.day,0⟩=true := (Moment.through_iff ..).mpr (Or.inl v)
      simp [List.filter,v,before,w,volume,g];omega
    simp [List.filter,v,before];omega

def find (c : Case) :=
  if ready c then scan c.book.reason.debt c.asOf c.book.reason.debt.units c.book.payments else none

theorem completed (c) :
    (∃ e, find c=some e) ↔ ready c=true ∧
      c.book.reason.debt.units≤volume c.book.reason.debt c.asOf c.book.payments := by
  cases h : ready c
  · simp [find,h]
  have a := ((valid ..).mp h).2.2.2.2.2.2.2.2
  simpa [find,h] using complete c.book.reason.debt c.asOf c.book.reason.debt.units
    c.book.payments (by omega)

theorem paidBy (c e) (h : find c=some e) :
    ready c=true ∧ e ∈ c.book.payments ∧ e.time.through c.asOf=true ∧
      Qualifies c.book.reason.debt e ∧ before c.book.reason.debt e.time c.book.payments <
      c.book.reason.debt.units ∧ last c.book e.time := by
  obtain ⟨a,v⟩ := (Defects.if_result ..).mp (show
    (if ready c then scan c.book.reason.debt c.asOf c.book.reason.debt.units c.book.payments
     else none)=some e from h)
  obtain ⟨_,_,_,_,_,_,_,xs,p⟩ := (valid ..).mp a
  obtain ⟨m,u,r,i,l⟩ := transition _ _ _ _ _ xs (by omega) v
  have w : delivered c.book e.time.day ≤ before c.book.reason.debt e.time c.book.payments :=
    yesterday _ _ _
  exact ⟨a,m,u,r,i,by omega,l⟩
end Dogma.Overdue.Period.Closing
