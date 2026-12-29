import Dogma.LotBandResult


set_option autoImplicit false
namespace Dogma.Amount.PieceOrder.Repeat.Bands.Cumulative
open Components MixedPayment

def calculate (d : Signed) : Nat → Parts → List (Item Delivery) → Journal
  | _,s,[] => .closed s
  | acc,s,e::es =>
    let n := e.what.units
    let xs := order d (acc+n)
    .post e.uid (allocation xs s n) (calculate d (acc+n) (remainder xs s n) es)

inductive Book (d : Signed) : Nat → Parts → List (Item Delivery) → Journal → Prop
  | done (acc s) : Book d acc s [] (.closed s)
  | next {acc s} {e : Item Delivery} {es z j t}
      (entry : Article (order d (acc+e.what.units)) s e.what.units z t)
      (later : Book d (acc+e.what.units) t es j) : Book d acc s (e::es) (.post e.uid z j)

theorem stepDown {d s n k z t} (h : Article (order d k) s n z t) (ok : Budget d s) :
    Budget d t := by
  obtain ⟨_,_,_,sum⟩ := h
  intro i
  have v := ok i
  rw [←sum] at v
  apply (within_iff ..).mpr
  intro p
  have w := (within_iff ..).mp v p
  rw [addValue] at w
  omega

theorem Book.invert {d acc s es j} (k : Book d acc s es j) (h : Budget d s) :
    gross es ≤ s.total ∧ calculate d acc s es=j := by
  induction k with
  | done => exact ⟨Nat.zero_le _,rfl⟩
  | @next acc s e es z j t p _ ih =>
    have u := ih (stepDown p h)
    have w := (rowSize p).2
    obtain ⟨_,eq,et⟩ := (article_iff _ _ _ _ _ (h (acc+e.what.units))).mp p
    have sum : gross (e::es)=e.what.units+gross es := rfl
    refine ⟨?_,by simp only [calculate,eq,et,u.2]⟩
    rw [sum]
    omega

theorem book_iff (d acc s es j) (h : Budget d s) :
    Book d acc s es j ↔ gross es ≤ s.total ∧ calculate d acc s es=j := by
  refine ⟨fun u => u.invert h,?_⟩
  rintro ⟨m,rfl⟩
  induction es generalizing s acc with
  | nil => exact .done _ _
  | cons e es ih =>
    have sum : gross (e::es)=e.what.units+gross es := rfl
    rw [sum] at m
    have entry : Article (order d (acc+e.what.units)) s e.what.units (allocation (order d (acc+e.what.units)) s e.what.units)
        (remainder (order d (acc+e.what.units)) s e.what.units) :=
      (article_iff _ _ _ _ _ (h (acc+e.what.units))).mpr ⟨by omega,rfl,rfl⟩
    have eq := (rowSize entry).2
    exact .next entry (ih _ _ (stepDown entry h) (by omega))

theorem Book.balance {d acc s es j} (k : Book d acc s es j) :
    ∃ z, j.remaining=some z ∧ z.total+gross es=s.total ∧ Within z s := by
  induction k with
  | done _ s =>
    exact ⟨s,rfl,rfl,(within_iff ..).mpr (fun _ => Nat.le_refl _)⟩
  | @next acc s e es x j t a _ ih =>
    obtain ⟨z,m,v,p⟩ := ih
    have sum : gross (e::es)=e.what.units+gross es := rfl
    have eq := (rowSize a).2
    refine ⟨z,m,by rw [sum]; omega,(within_iff ..).mpr ?_⟩
    intro i
    obtain ⟨_,_,_,rfl⟩ := a
    have u := (within_iff ..).mp p i
    rw [addValue]
    omega

theorem Book.origin {d acc s es j} (h : Book d acc s es j) {n u x} (a : Posted j n u x) :
    ∃ e ∈ es,e.uid=u ∧ x.total=e.what.units := by
  induction h generalizing n u x with
  | done => cases a
  | @next acc s e es z j t h _ ih =>
    cases a with
    | here => exact ⟨e,.head _,rfl,(rowSize h).1⟩
    | later l =>
      obtain ⟨d,m,v⟩ := ih l
      exact ⟨d,.tail _ m,v⟩

theorem Book.once {d acc p es j} (h : Book d acc p es j) (ordered : Trace.Admissible es)
    {n m u x y} (a : Posted j n u x) (b : Posted j m u y) : n=m ∧ x=y := by
  induction h generalizing n m u x y with
  | done => cases a
  | @next _ _ e es _ book _ _ later ih =>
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


theorem Book.present {d acc s es j} (h : Book d acc s es j) (e) (a : e ∈ es) :
    ∃ n z, Posted j n e.uid z ∧ z.total=e.what.units := by
  induction h with
  | done => cases a
  | next k _ ih =>
    rcases List.mem_cons.mp a with rfl|t
    · exact ⟨0,_,.here,(rowSize k).1⟩
    obtain ⟨n,z,p,u⟩ := ih t
    exact ⟨n+1,z,.later p,u⟩

theorem firstAfter (d : Signed) (acc : Nat) (p es : List (Item Delivery)) (e : Item Delivery) (xs : Parts) :
    let inputs := p ++ e::es
    let j := calculate d acc xs inputs
    ∃ s, Posted j p.length e.uid
      (allocation (order d (acc + gross p + e.what.units)) s e.what.units) := by
  induction p generalizing acc xs with
  | nil => exact ⟨xs,by simp only [List.nil_append,List.length_nil,calculate,gross,Nat.add_zero]; exact .here⟩
  | cons a p ih =>
    obtain ⟨s,k⟩ := ih (acc+a.what.units) (remainder (order d (acc+a.what.units)) xs a.what.units)
    refine ⟨s,?_⟩
    have w : gross (a::p)=a.what.units+gross p := rfl
    simp only [List.cons_append,List.length_cons,calculate,w,←Nat.add_assoc]
    exact .later k

end Dogma.Amount.PieceOrder.Repeat.Bands.Cumulative
