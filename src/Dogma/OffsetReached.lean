import Dogma.OffsetRoleReview
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.Register.Audit.Dates.Roles



def Reached (m : Copies) (r : Registry) (p : Policy) (s : Ledger)
    (es : List Event) (ls : List Line) (e : Event) (l : Line) (z : Ledger) :=
  ∃ as_ bs us vs, es=as_++e::bs ∧ ls=us++l::vs ∧
    Admits m r p s as_ us z ∧ row m r p z e=.ok l

theorem belongs (m r p s es ls e l z) (h : Reached m r p s es ls e l z) :
    e ∈ es ∧ l ∈ ls ∧ e.uid=l.event ∧ row m r p z e=.ok l := by
  obtain ⟨as_,bs,us,vs,rfl,rfl,_,q⟩ := h
  exact ⟨List.mem_append_of_mem_right _ (List.mem_cons_self ..),
    List.mem_append_of_mem_right _ (List.mem_cons_self ..),((row_iff ..).mp q).2.2.1,q⟩

theorem bounded (m r p es ls e l z) (h : Reached m r p {} es ls e l z) :
    Lawful r z ∧ Lawful r (apply z l.action) := by
  obtain ⟨as_,bs,us,vs,rfl,rfl,ad,q⟩ := h
  have start : Lawful r {} := by intro i c _;exact Nat.zero_le _
  have before := (allSteps (steps (detail ad)) start 0).1
  have safe := ((okRow ..).mp ((row_iff ..).mp q).2.1).2
  exact ⟨before,safePost before safe⟩

theorem reached_iff (m r p s es l) :
    l ∈ (advance m r p s es).lines ↔
      ∃ e z, Reached m r p s es (advance m r p s es).lines e l z := by
  refine ⟨?_,?_⟩
  · induction es generalizing s with
    | nil => simp [advance]
    | cons e es ih =>
      intro h
      cases q : row m r p s e with
      | error => simp [advance,q] at h
      | ok a =>
        simp only [advance,q,List.mem_cons] at h ⊢
        rcases h with rfl|mem
        · exact ⟨e,s,[],es,[],_,rfl,rfl,.nil _,q⟩
        obtain ⟨x,t,as_,bs,us,vs,hx,hl,seen,hit⟩ := ih _ mem
        exact ⟨x,t,e::as_,bs,a::us,vs,congrArg (e::·) hx,congrArg (a::·) hl,
          .next q seen,hit⟩
  rintro ⟨e,z,h⟩
  exact (belongs _ _ _ _ _ _ _ _ _ h).2.1

theorem onTape (g m r p v w es d rows) (ok : review g m r p v w es d=.ok rows)
    (x z ds l) (mem : (x,some (z,ds)) ∈ rows) :
    l ∈ z.lines ↔ ∃ e s,
      Reached m (Ban.registry (register g r) v w x) (runPolicy p)
        {} (through es d) z.lines e l s := by
  have hist := ((each _ _ _ _ _ _ _ _ _ ok _ _ _).mp mem).2.2.1
  rw [←(advance_iff ..).mpr hist]
  exact reached_iff ..

end Dogma.Offset.Register.Audit.Dates.Roles
