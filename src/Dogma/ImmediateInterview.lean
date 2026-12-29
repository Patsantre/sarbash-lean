import Dogma.ImmediateConsequences
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 30000
namespace Dogma.Repeat.Immediate.SeriesLink
open Life Life.Ledger Mixed Revision Integrated Common

variable {i : Integrated.Request} {s : Packet} {q : Question} {u : Answer}
  {b : Hearing} {k : Series.Version} {a : Series.Entry}



theorem shared (h : Admitted i s q u b k) (p : Path) :
    p ∈ Hearing.active s q b k ↔
    ∀ x ∈ k.course, (∀ r, x.history.pick q.plan.election=some r → r=p) ∧
      ((p=.refund ∧ (Hearing.rights s q b x).refund=true) ∨
       (p=.repeatRegress ∧ (Hearing.rights s q b x).regress=true)) := by
  obtain ⟨d,t,hk⟩ := old h
  obtain ⟨ne,_,_,whole⟩ := Public.noEmpty _ _ _ _ t k hk
  rw [Hearing.active,List.mem_filter,whole]
  constructor
  · rintro ⟨r,g⟩ x j
    obtain ⟨l,⟨rfl,z⟩|⟨rfl,z⟩⟩ := r x j
    · exact ⟨l,Or.inl ⟨rfl,Bool.and_eq_true _ _ |>.mpr ⟨z,g⟩⟩⟩
    · exact ⟨l,Or.inr ⟨rfl,Bool.and_eq_true _ _ |>.mpr ⟨z,g⟩⟩⟩
  · intro y
    have go : ∀ x ∈ k.course, Series.Available (form q b.letter) x p ∧
        covers (gate s q b.letter) p=true := by
      intro x g
      obtain ⟨l,⟨rfl,z⟩|⟨rfl,z⟩⟩ := y x g
      · simp only [Hearing.rights,narrow,Bool.and_eq_true] at z
        exact ⟨⟨l,Or.inl ⟨rfl,z.1⟩⟩,z.2⟩
      · simp only [Hearing.rights,narrow,Bool.and_eq_true] at z
        exact ⟨⟨l,Or.inr ⟨rfl,z.1⟩⟩,z.2⟩
    refine ⟨fun x g => (go x g).1,?_⟩
    cases e : k.course with
    | nil => contradiction
    | cons x xs => exact (go x (by simp [e])).2

structure Line where
  source : EventId
  offered : List Path
  used : List Model.Recourse
  paid : Nat
  received : Nat
  regained : Nat
  document : Bool
  elected : Option Path
  permitted : Rights
  decision : Outcome
  deriving DecidableEq, Repr

def inspectLine (s : Packet) (q : Question) (b : Hearing) (x : Series.Entry) : Line :=
  let h := x.history
  ⟨Series.origin x,h.actual.proposed,h.actual.payments,h.actual.paid,h.file.received,
    h.returned,h.filedFully,h.pick q.plan.election,Hearing.rights s q b x,x.row.result⟩

structure Table where
  notice : Pair.Letter
  lapse : Bool
  choices : List Path
  entries : List Line
  deriving DecidableEq, Repr

def describe (s : Packet) (q : Question) (b : Hearing) (k : Series.Version) : Table :=
  ⟨b.letter,missed s b.letter q.plan.notice.trigger,Hearing.active s q b k,
    k.course.map (inspectLine s q b)⟩

def tables (s : Packet) (q : Question) (bs : List Hearing) :=
  bs.bind fun b => (Hearing.accepts s q b).map (describe s q b)

def inquire (i : Integrated.Request) (s : Packet) (q : Question) :=
  (consult i s q).map fun t => (t.1,tables s q t.2)

theorem reported (i s q u t) :
    (∃ ts, inquire i s q=.ok (u,ts) ∧ t ∈ ts) ↔
      ∃ b k, Admitted i s q u b k ∧ describe s q b k=t := by
  constructor
  · rintro ⟨ts,h,p⟩
    cases g : consult i s q with
    | error => simp [inquire,g,Except.map] at h
    | ok x =>
      obtain ⟨u,bs⟩ := x
      simp only [inquire,g,Except.map,Except.ok.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp only [tables,Joint.collect,List.mem_map] at p
      obtain ⟨b,a,k,m,rfl⟩ := p
      exact ⟨b,k,⟨⟨bs,g,a⟩,m⟩,rfl⟩
  · rintro ⟨b,k,⟨⟨bs,g,a⟩,m⟩,rfl⟩
    refine ⟨tables s q bs,by simp [inquire,g,Except.map],?_⟩
    simp only [tables,Joint.collect,List.mem_map]
    exact ⟨b,a,k,m,rfl⟩

end Dogma.Repeat.Immediate.SeriesLink
