import Dogma.ImmediateInterview
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 30000
namespace Dogma.Repeat.Immediate.SeriesLink
open Life Life.Ledger Mixed Revision Integrated Common




structure RegisterLine where
  id : EventId
  file : FilingReview.Report
  recorded : Option Path
  cash : Integrated.Routes
  returned : Nat
  deriving Repr, DecidableEq

def original (z : Integrated.Report) (n : EventId) : RegisterLine :=
  ⟨n,(z.query n).regress,z.answer.choice n,z.routes n .excess,
    (z.query n).balance.returned⟩

def inventory (i : Integrated.Request) (n : EventId) : Except Fault (List RegisterLine) :=
  match Integrated.evaluate i strict with
  | .error e => .error (.history e)
  | .ok z =>
    match duty z n with
    | none => .error (.noBasis (reason z n))
    | some d => .ok ((Series.sources z d).map (original z))




def showBoth (i : Integrated.Request) (s : Packet) (q : Question) :=
  (inventory i q.discharge,inquire i s q)

theorem inventory_iff (i n xs) : inventory i n=.ok xs ↔
    ∃ z d, Integrated.Recorded i z ∧ z.passes strict=true ∧ Required z n d ∧
      xs=(Series.sources z d).map (original z) := by
  constructor
  · intro h
    cases e : Integrated.evaluate i strict with
    | error => simp [inventory,e] at h
    | ok z =>
      cases a : duty z n with
      | none => simp [inventory,e,a] at h
      | some d =>
        simp only [inventory,e,a,Except.ok.injEq] at h
        exact ⟨z,d,(Integrated.graph.mp e).1,(Integrated.graph.mp e).2,(duty_iff ..).mp a,h.symm⟩
  rintro ⟨z,d,r,v,p,rfl⟩
  simp only [inventory,Integrated.graph.mpr ⟨r,v⟩,(duty_iff ..).mpr p]

theorem bills (i n xs) (h : inventory i n=.ok xs) :
    ∃ z d, Integrated.evaluate i strict=.ok z ∧ duty z n=some d ∧
      ∀ x, x ∈ xs ↔ ∃ l ∈ z.answer.principal.book.entries, x=original z l.event.id ∧
      before d.paid l.event=true ∧ d.paid.debt=l.event.debt ∧
      ∃ k, 0<k ∧ l.event.fact=.paid d.surety z.answer.principal.book.terms.creditor d.debtor k := by
  obtain ⟨z,d,r,v,p,rfl⟩ := (inventory_iff ..).mp h
  refine ⟨z,d,Integrated.graph.mpr ⟨r,v⟩,(duty_iff ..).mpr p,?_⟩
  intro x
  simp only [List.mem_map,Series.required]
  constructor
  · rintro ⟨_,⟨l,m,rfl,b,e,g⟩,rfl⟩; exact ⟨l,m,rfl,b,e,g⟩
  rintro ⟨l,m,rfl,b,e,g⟩; exact ⟨_,⟨l,m,rfl,b,e,g⟩,rfl⟩

def replay (a : Series.Entry) : RegisterLine :=
  ⟨Series.origin a,a.history.file,a.history.recorded,a.history.actual,a.history.returned⟩



theorem projected {i s q u b k} (h : Admitted i s q u b k) :
    (showBoth i s q).1=.ok (k.course.map replay) := by
  obtain ⟨z,_,_,ev,_,_,_,d,_,_,tags,ids,f⟩ := whole h
  refine (inventory_iff ..).mpr ⟨z,u.duty,(Integrated.graph.mp ev).1,(Integrated.graph.mp ev).2,
    (duty_iff ..).mp d,?_⟩
  rw [← ids,← tags,List.map_map]
  have sameRows (l : List Series.Entry) (f g : Series.Entry → RegisterLine)
      (eq : ∀ a ∈ l, f a=g a) : l.map f=l.map g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map,eq a (.head _),ih (fun b m => eq b (.tail _ m))]
  apply sameRows
  intro a mem
  obtain ⟨_,c,_,p⟩ := f a mem
  have same : Series.origin a=c.source := (Pair.matchSource _ _ _ p).2.2.1
  simp only [Function.comp_apply,replay,same]
  have j := p.2
  rw [j]
  rfl

theorem sameRecord {i s q u b k s' q' u' b' k'} (h : Admitted i s q u b k)
    (h' : Admitted i s' q' u' b' k') (d : q.discharge=q'.discharge) :
    k.course.map replay=k'.course.map replay := by
  have a : inventory i q.discharge=.ok _ := projected h
  rw [d] at a
  exact Except.ok.inj (a.symm.trans (projected h'))

theorem recordAlone (i s) (q : Question) (s') (q' : Question) (d : q.discharge=q'.discharge) :
    (showBoth i s q).1=(showBoth i s' q').1 := by simp [showBoth,d]
end Dogma.Repeat.Immediate.SeriesLink
