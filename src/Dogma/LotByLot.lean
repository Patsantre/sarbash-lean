import Dogma.LotRenewal
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Amount.PieceOrder.Repeat
open Components MixedPayment

theorem rowSize {xs s p z t} (k : Article xs s p z t) : z.total=p ∧ t.total+p=s.total := by
  obtain ⟨_,_,w,v⟩ := k
  obtain ⟨a,rfl⟩ := (funded_iff ..).mp w
  have eq := charged _ _ a
  have u := congrArg Parts.total v
  rw [sumAdd,eq,Nat.add_comm] at u
  exact ⟨eq,u⟩

theorem shrinking {xs s p z t} (k : Article xs s p z t) (h : Within s (total xs)) :
    Within t (total xs) := by
  obtain ⟨_,_,_,m⟩ := k
  rw [←m] at h
  apply (within_iff ..).mpr
  intro i
  have w := (within_iff ..).mp h i
  rw [addValue] at w
  omega

def calculate (xs : List Lot) : Parts → List (Item Delivery) → Journal
  | s,[] => .closed s
  | s,e::es => .post e.uid (allocation xs s e.what.units)
      (calculate xs (remainder xs s e.what.units) es)

inductive Book (xs : List Lot) : Parts → List (Item Delivery) → Journal → Prop
  | done (s) : Book xs s [] (.closed s)
  | next {s} {e : Item Delivery} {es z j t} (entry : Article xs s e.what.units z t)
      (later : Book xs t es j) : Book xs s (e::es) (.post e.uid z j)

theorem Book.invert {xs s es j} (k : Book xs s es j) (h : Within s (total xs)) :
    gross es ≤ s.total ∧ calculate xs s es=j := by
  induction k with
  | done => exact ⟨Nat.zero_le _,rfl⟩
  | @next s e es z j t p _ ih =>
    have u := ih (shrinking p h)
    have w := (rowSize p).2
    obtain ⟨_,eq,et⟩ := (article_iff _ _ _ _ _ h).mp p
    have sum : gross (e::es)=e.what.units+gross es := rfl
    refine ⟨?_,by rw [calculate,eq,et,u.2]⟩
    rw [sum]
    omega

theorem book_iff (xs s es j) (h : Within s (total xs)) :
    Book xs s es j ↔ gross es ≤ s.total ∧ calculate xs s es=j := by
  refine ⟨fun u => u.invert h,?_⟩
  rintro ⟨m,rfl⟩
  induction es generalizing s with
  | nil => exact .done _
  | cons e es ih =>
    have sum : gross (e::es)=e.what.units+gross es := rfl
    rw [sum] at m
    have entry : Article xs s e.what.units (allocation xs s e.what.units)
        (remainder xs s e.what.units) :=
      (article_iff _ _ _ _ _ h).mpr ⟨by omega,rfl,rfl⟩
    have eq := (rowSize entry).2
    exact .next entry (ih _ (shrinking entry h) (by omega))

theorem Book.balance {xs s es j} (k : Book xs s es j) :
    ∃ z, j.remaining=some z ∧ z.total+gross es=s.total ∧ Within z s := by
  induction k with
  | done s =>
    exact ⟨s,rfl,rfl,(within_iff ..).mpr (fun _ => Nat.le_refl _)⟩
  | @next s e es x j t a _ ih =>
    obtain ⟨z,m,v,p⟩ := ih
    have sum : gross (e::es)=e.what.units+gross es := rfl
    have eq := (rowSize a).2
    refine ⟨z,m,by rw [sum]; omega,(within_iff ..).mpr ?_⟩
    intro i
    obtain ⟨_,_,_,rfl⟩ := a
    have u := (within_iff ..).mp p i
    rw [addValue]
    omega

theorem Book.origin {xs s es j} (h : Book xs s es j) {n u x} (a : Posted j n u x) :
    ∃ e ∈ es,e.uid=u ∧ x.total=e.what.units := by
  induction h generalizing n u x with
  | done => cases a
  | @next s e es z j t h _ ih =>
    cases a with
    | here => exact ⟨e,.head _,rfl,(rowSize h).1⟩
    | later l =>
      obtain ⟨d,m,v⟩ := ih l
      exact ⟨d,.tail _ m,v⟩

theorem Book.once {xs p es j} (h : Book xs p es j) (ordered : Trace.Admissible es)
    {n m u x y} (a : Posted j n u x) (b : Posted j m u y) : n=m ∧ x=y := by
  induction h generalizing n m u x y with
  | done => cases a
  | @next _ e es _ book _ _ later ih =>
    cases ordered with
    | cons _ _ good sep =>
      have absent {i w} (v : Posted book i e.uid w) : False := by
        obtain ⟨d,hd,id,_⟩ := later.origin v
        exact (sep d hd).1 id.symm
      cases a with
      | here =>
        cases b with
        | here => exact ⟨rfl,rfl⟩
        | later v => exact False.elim (absent v)
      | later v =>
        cases b with
        | here => exact False.elim (absent v)
        | later w =>
          obtain ⟨rfl,rfl⟩ := ih good v w
          exact ⟨rfl,rfl⟩


theorem Book.present {xs s es j} (h : Book xs s es j) (e) (a : e ∈ es) :
    ∃ n z, Posted j n e.uid z ∧ z.total=e.what.units := by
  induction h with
  | done => cases a
  | next k _ ih =>
    rcases List.mem_cons.mp a with rfl|t
    · exact ⟨0,_,.here,(rowSize k).1⟩
    obtain ⟨n,z,p,u⟩ := ih t
    exact ⟨n+1,z,.later p,u⟩
end Dogma.Amount.PieceOrder.Repeat
