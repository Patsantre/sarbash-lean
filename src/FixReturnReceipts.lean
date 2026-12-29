import FixReturnClock
set_option autoImplicit false
namespace Revision.DerivedReturn
open Life Life.Ledger Mixed

variable {i : Input} {a : Answer} {b z : Accounts} {p : Model.Rules}
  {u : Model.Answer} {d : Evidence} {e : Event} {r : Payment} {es : List Event}



theorem details (h : authorize u d p e = .ok r) :
    ∃ (m : Model.Recourse) (l : Line) (c : Claim), ∃ w x y k n,
      marks p e = [m] ∧ e.fact = .paid c.debtor c.holder w n ∧
      u.book.lookup m.source = some l ∧ before l.event e = true ∧
      l.event.fact = .paid x y w k ∧ candidate u m.source m.path = .ok c ∧
      d.status l.event m.path = .supported ∧ r = ⟨m.source,m.path,n,c.due⟩ := by
  simp only [authorize,bind,Except.bind,pure,Except.pure] at h
  repeat' first | contradiction | split at h
  rename_i m hm _ _ _ w n he _ l hl lt _ x y _ k hs _ c hc persons doc _
  cases Except.ok.inj h
  have real : candidate u m.source m.path = .ok c := by
    cases h' : candidate u m.source m.path <;> simp [h',Except.mapError] at hc
    exact congrArg Except.ok hc
  simp at lt persons doc
  obtain ⟨⟨hp,hd⟩,hw⟩ := persons
  exact ⟨m,l,c,w,x,y,k,n,hm,by rw [hp,hd,he],hl,lt,by rw [hw] at hs; exact hs,real,doc,rfl⟩

theorem transfer (h : applyPayment u b r = .ok z) :
    0 < r.amount ∧ z r.source = ⟨some r.path,(b r.source).paid + r.amount⟩ ∧
      ∀ j, j ≠ r.source → z j = b j := by
  unfold applyPayment at h
  split at h
  · contradiction
  next v eq =>
    obtain ⟨pos,_,_,rfl⟩ := post_exact.mp eq
    cases Except.ok.inj h
    exact ⟨pos,by simp,fun j ne => by simp [ne]⟩



theorem accounted (lim : ∀ j, (b j).paid ≤ capacity u j) (h : settle u d p b es = .ok z)
    (j : EventId) (q : Path) :
    (b j).paid + received (es.filter (linked p j q)) ≤ (z j).paid ∧
    ((z j).chosen = some q → (b j).paid + received (es.filter (linked p j q)) = (z j).paid) := by
  induction es generalizing b with
  | nil =>
    cases Except.ok.inj h
    exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | cons e es ih =>
    simp only [settle] at h
    split at h
    · contradiction
    next r auth =>
      split at h
      · contradiction
      next mid pay =>
        have step := step_safe lim pay
        have tail := settle_safe step.limit h
        obtain ⟨le,eq⟩ := ih step.limit h
        obtain ⟨m,_,c,_,_,_,_,n,mark,fact,_,_,_,_,_,rfl⟩ := details auth
        obtain ⟨_,same,other⟩ := transfer pay
        by_cases src : m.source = j
        · subst j
          have locked := tail.locked m.source m.path (by rw [same])
          rw [same] at le eq
          by_cases way : m.path = q
          · subst q
            simp only [List.filter_cons,linked,mark,eq_self,true_and,decide_True,↓reduceIte,received,amount,
              fact,← Nat.add_assoc]
            exact ⟨le,eq⟩
          · have diff : (z m.source).chosen ≠ some q := by simp [locked,way]
            have small := Nat.le_trans (Nat.add_le_add_right
              (Nat.le_add_right (b m.source).paid n) _) le
            simpa [List.filter_cons,linked,mark,way,diff] using small
        · rw [other j (Ne.symm src)] at le eq
          simpa [List.filter_cons,linked,mark,src] using And.intro le eq

theorem row_authorized (lim : ∀ j, (b j).paid ≤ capacity u j)
    (h : settle u d p b es = .ok z) (m : e ∈ es) :
    ∃ r, authorize u d p e = .ok r ∧ 0 < r.amount ∧ (z r.source).chosen = some r.path := by
  induction es generalizing b with
  | nil => contradiction
  | cons x es ih =>
    simp only [settle] at h
    split at h
    · contradiction
    next r auth =>
      split at h
      · contradiction
      next mid pay =>
        have step := step_safe lim pay
        rcases List.mem_cons.mp m with rfl|mem
        · obtain ⟨pos,same,_⟩ := transfer pay
          exact ⟨r,auth,pos,(settle_safe step.limit h).locked _ _ (by rw [same])⟩
        · exact ih step.limit h mem


theorem amounts (h : Revision.evaluate i = .ok a) (j : EventId) (q : Path) :
    received (payments i.story.rules a.events j q) ≤ (a.accounts j).paid ∧
    ((a.accounts j).chosen = some q →
      received (payments i.story.rules a.events j q) = (a.accounts j).paid) := by
  rw [(accepted h).2.2.2.1]
  have totals := accounted (b := fun _ => {}) (fun _ => Nat.zero_le _)
    (accepted h).2.2.1 j q
  simpa only [Nat.zero_add] using totals

theorem payment_source (h : Revision.evaluate i = .ok a) {j : EventId} {q : Path}
    (m : e ∈ payments i.story.rules a.events j q) :
    (a.accounts j).chosen = some q ∧ 0 < amount e ∧
      ∃ (l : Line) (c : Claim), ∃ w x y k,
        e.fact = .paid c.debtor c.holder w (amount e) ∧
        a.principal.book.lookup j = some l ∧ before l.event e = true ∧
        l.event.fact = .paid x y w k ∧ candidate a.principal j q = .ok c ∧
        i.evidence.status l.event q = .supported := by
  rw [(accepted h).2.2.2.1] at m
  obtain ⟨mem,tag⟩ := List.mem_filter.mp m
  obtain ⟨_,auth,pos,key⟩ := row_authorized (b := fun _ => {}) (fun _ => Nat.zero_le _)
    (accepted h).2.2.1 mem
  obtain ⟨t,l,c,w,x,y,k,n,mark,fact,hit,lt,src,cand,doc,rfl⟩ := details auth
  simp [linked,mark] at tag
  obtain ⟨rfl,rfl⟩ := tag
  have val : amount e = n := by simp [amount,fact]
  rw [val]
  exact ⟨key,pos,l,c,w,x,y,k,fact,hit,lt,src,cand,doc⟩

theorem book_mem (h : Revision.evaluate i = .ok a) {l : Line} {j : EventId}
    (hit : a.principal.book.lookup j = some l) : l.event ∈ a.events ∧ l.event.id = j := by
  have der := (Model.graph _ _).mp (accepted h).1
  obtain ⟨inside,id⟩ := Compare.D.findSource hit
  have main : l.event ∈ a.principal.book.events := List.mem_map.mpr ⟨l,inside,rfl⟩
  rw [(Model.whole der).2.2.1,← ((Timeline.prepare_iff _ _).mp der.prepared).2.2] at main
  obtain ⟨all,own,day⟩ := (Timeline.mem_project ..).mp main
  rw [(accepted h).2.2.2.1]
  exact ⟨(Timeline.mem_project ..).mpr ⟨(List.mem_filter.mp all).1,own,day⟩,id⟩

end Revision.DerivedReturn
