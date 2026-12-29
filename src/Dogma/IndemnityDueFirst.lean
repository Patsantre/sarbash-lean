import Dogma.IndemnityPassAmount




set_option autoImplicit false
namespace Dogma.Indemnify.Title.Pass.Pact
def received (c : Case) (n : Nat) (es : Payments) :=
  volume (obligation c.file.terms n) c.window.cut es

def before (c : Case) (n : Nat) (es : Payments) (e : Item Delivery) :=
  let b := obligation c.file.terms n
  (es++[e]).all (fun x => b.direct x && x.time.through c.window.cut) &&
    decide (received c n es<n ∧ n≤received c n es+e.what.units)

def First (c : Case) (n : Nat) (es : Payments) (e : Item Delivery) :=
  let b := obligation c.file.terms n
  (∀ x ∈ es++[e],Qualifies b x ∧ x.time.through c.window.cut=true) ∧
    ∃ y,Received b c.window.cut es y ∧ y<n ∧ n≤y+e.what.units

theorem first (c n es e) : before c n es e=true ↔ First c n es e := by
  simp [before,First,received,List.all_eq_true,direct_iff,←received_iff]

theorem sum (b : Bond) (t) (es : Payments) (e : Item Delivery)
    (h : Qualifies b e) (k : e.time.through t=true) :
    volume b t (es++[e])=volume b t es+e.what.units := by
  induction es with
  | nil => simp [volume,k,(direct_iff ..).mpr h]
  | cons u us ih =>
    simp only [List.cons_append,volume,Nat.add_assoc]
    exact congrArg (Nat.add _) ih

theorem crossed (c n es e) (h : First c n es e) :
    received c n es<n ∧ n≤received c n (es++[e]) := by
  obtain ⟨a,b⟩ := h.1 e (List.mem_append_of_mem_right _ (List.mem_cons_self ..))
  obtain ⟨k,m,l,r⟩ := h.2
  rw [←received_iff] at m
  unfold received
  rw [sum _ _ _ _ a b,m]
  exact ⟨l,r⟩

def run (c : Case) (d : Document) (es : Payments) (e : Item Delivery) :=
  (books c (es++[e])).map fun b =>
    (b, if linked c d (es++[e]) b.agreed && before c b.agreed es e then
      assign c.file .whole b.agreed (start c.file) e else none)

def Entitled (c : Case) (d : Document) (es : Payments) (e : Item Delivery)
    (b : Books) (z : Cession.Share) :=
  Ledger c (es++[e]) b ∧ Foundation c d (es++[e]) ∧ First c b.agreed es e ∧
    Cession.Split c.file.original (change c.file e) c.file.original.b.units z

theorem run_iff (c d es e b z) :
    run c d es e=some (b,some z) ↔ Entitled c d es e b z := by
  have a : run c d es e=some (b,some z) ↔
      books c (es++[e])=some b ∧ linked c d (es++[e]) b.agreed=true ∧
      First c b.agreed es e ∧ assign c.file .whole b.agreed (start c.file) e=some z := by
    cases h : books c (es++[e]) with
    | none => simp [run,h]
    | some t =>
      by_cases j : t=b
      · subst t
        simp only [run,h,Option.map,Option.some.injEq,Prod.mk.injEq,true_and,
          Defects.if_result,Bool.and_eq_true,and_assoc,first]
      simp [run,h,j]
  rw [a,books_iff,passes]
  unfold Entitled
  have fixed (l : Ledger c (es++[e]) b) (m : First c b.agreed es e) :
      request .whole b.agreed (start c.file) e=c.file.original.b.units := by
    have f := l.1.1
    have g := (m.1 e (List.mem_append_of_mem_right _ (List.mem_cons_self ..))).1.2.2.2
    have t : 0<min b.agreed e.what.units := Nat.lt_min.mpr ⟨f,g⟩
    simp [request,credit,start,State.recovery,t]
  constructor
  · rintro ⟨l,k,m,_,_,_,_,_,_,_,s⟩
    rw [fixed l m] at s
    simp only [start,Nat.min_self] at s
    exact ⟨l,(linked_iff _ _ _ _ l).mp k,m,s⟩
  · rintro ⟨l,k,m,s⟩
    have sl := k.2.2.2.1
    simp only [evidence,Bool.and_eq_true,and_assoc] at sl
    have pay := (m.1 e (List.mem_append_of_mem_right _ (List.mem_cons_self ..))).1
    have direct := (direct_iff ..).mpr pay
    have since := l.2.1.2 e (List.mem_append_of_mem_right _ (List.mem_cons_self ..))
      ((direct_iff ..).mp direct)
    have r := k.2.2.2.2.1
    refine ⟨l,(linked_iff _ _ _ _ l).mpr k,m,k.1,k.2.1.2.2.2.2.2.2,sl.1,
      pay,since,r,by rw [fixed l m];exact r,?_⟩
    rw [fixed l m]
    simp only [start,Nat.min_self]
    exact s
end Dogma.Indemnify.Title.Pass.Pact
