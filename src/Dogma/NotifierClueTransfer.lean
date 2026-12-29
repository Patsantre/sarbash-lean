import Dogma.NotifierClueMail




set_option autoImplicit false
namespace Dogma.NotifierClue
open Assumption Assumption.Inbox

def history (j : Band) (f : Dossier) (ms : List Notice) (t : Moment) : Option Progress :=
  (Notifier.events f.rule f.deal f.votes t f.consent (letters j .facts f ms)).map
    (fun d => match d with | some k => .changed k | none => .wait)

def recordAt (j : Band) (f : Dossier) (ms : List Notice) (t seen : Moment) :=
  Notifier.read f.rule f.deal f.votes t seen f.consent (letters j (.byDate seen) f ms)



def agree (broad narrow : Option Progress) : Option Progress :=
  match broad with
  | some (.changed d) => if narrow == some (.changed d) then broad else some .unknown
  | x => x

def transfer (f : Dossier) (ms : List Notice) (t : Moment) :=
  if t.through f.completeThrough then
    agree (history .inclusive f ms t) (history .certain f ms t)
  else some .unknown

def known (f : Dossier) (ms : List Notice) (t seen : Moment) :=
  if t.through f.completeThrough then
    agree (recordAt .inclusive f ms t seen) (recordAt .certain f ms t seen)
  else some .unknown

theorem agree_iff (x y d) :
    agree x y = some (.changed d) ↔ x = some (.changed d) ∧ y = some (.changed d) := by
  cases x with
  | none => simp [agree]
  | some z =>
    cases z <;> simp [agree]
    split <;> simp_all
    intro h
    subst d
    assumption

theorem history_iff (j f ms t d) :
    history j f ms t = some (.changed d) ↔
      ∃ s, Notifier.Formed f.deal f.votes t f.consent s ∧
        Arrived j f ms s t d ∧ ∀ q, Arrived j f ms s t q → d.through q = true := by
  have base : history j f ms t = some (.changed d) ↔
      Notifier.events f.rule f.deal f.votes t f.consent (letters j .facts f ms) = some (some d) := by
    unfold history
    cases Notifier.events f.rule f.deal f.votes t f.consent (letters j .facts f ms) with
    | none => simp
    | some x => cases x <;> simp
  simp only [base, Notifier.events_iff, Notifier.Fact, arrived_iff]



def Safe (j : Band) (f : Dossier) (ms : List Notice) (s t seen d : Moment) :=
  ∀ m ∈ ms, Admits j (.byDate seen) f m →
    Notifier.coherent f.rule f.deal s t seen (m.letter f.deal.ref.incoming) = true ∧
    (Relevant f s t m → m.established.through seen = false → d.through m.sent = true)

theorem first_iff (j f ms s t seen d) :
    Notifier.First f.rule f.deal s t seen (letters j (.byDate seen) f ms) d ↔
      t.through seen = true ∧ Established j f ms s t seen d ∧
      (∀ q, Established j f ms s t seen q → d.through q = true) ∧ Safe j f ms s t seen d := by
  simp only [Notifier.First, established_iff]
  constructor
  · rintro ⟨e,c,h,u,k⟩
    refine ⟨e,h,u,?_⟩
    intro m mh a
    have w := (letters_iff ..).mpr ⟨m,mh,a,rfl⟩
    exact ⟨c _ w,fun z => k _ w ((relevant_iff ..).mpr z)⟩
  · rintro ⟨e,h,u,k⟩
    refine ⟨e,?_,h,u,?_⟩
    · intro l ml
      obtain ⟨m,mh,a,rfl⟩ := (letters_iff ..).mp ml
      exact (k m mh a).1
    · intro l ml z
      obtain ⟨m,mh,a,rfl⟩ := (letters_iff ..).mp ml
      exact (k m mh a).2 ((relevant_iff ..).mp z)

theorem record_iff (j f ms t seen d) :
    recordAt j f ms t seen = some (.changed d) ↔
      ∃ s, Notifier.Formed f.deal f.votes t f.consent s ∧ t.through seen = true ∧
        Established j f ms s t seen d ∧
        (∀ q, Established j f ms s t seen q → d.through q = true) ∧ Safe j f ms s t seen d := by
  rw [recordAt, Notifier.read_iff]
  simp only [first_iff]
  constructor
  · rintro ⟨s,⟨x,y,z,_,w⟩,g,k⟩
    exact ⟨s,⟨⟨x,y,z,by simp [Moment.through_iff],w⟩,g⟩,k⟩
  · rintro ⟨s,⟨⟨x,y,z,_,w⟩,g⟩,k⟩
    exact ⟨s,⟨x,y,z,k.1,w⟩,g,k⟩

theorem arrived_included {f ms s t d} (h : Arrived .certain f ms s t d) :
    Arrived .inclusive f ms s t d := by
  obtain ⟨m,mh,a,k⟩ := h
  exact ⟨m,mh,included a,k⟩

theorem established_included {f ms s t seen d} (h : Established .certain f ms s t seen d) :
    Established .inclusive f ms s t seen d := by
  obtain ⟨m,mh,a,k⟩ := h
  exact ⟨m,mh,included a,k⟩

theorem same_signing {f : Dossier} {t s u}
    (h : Notifier.Formed f.deal f.votes t f.consent s)
    (g : Notifier.Formed f.deal f.votes t f.consent u) : s = u :=
  Option.some.inj (h.1.2.2.2.2.symm.trans g.1.2.2.2.2)

theorem transfer_iff (f ms t d) :
    transfer f ms t = some (.changed d) ↔
    t.through f.completeThrough = true ∧
    ∃ s, Notifier.Formed f.deal f.votes t f.consent s ∧
      Arrived .certain f ms s t d ∧ ∀ q, Arrived .inclusive f ms s t q → d.through q = true := by
  unfold transfer
  cases t.through f.completeThrough <;> simp [agree_iff, history_iff]
  constructor
  · rintro ⟨⟨s,g,_,u⟩,k,w,h,_⟩
    have eq := same_signing (f := f) g w
    subst k
    exact ⟨s,g,h,u⟩
  · rintro ⟨s,g,h,u⟩
    exact ⟨⟨s,g,arrived_included h,u⟩,s,g,h,fun q k => u q (arrived_included k)⟩

theorem known_iff (f ms t seen d) :
    known f ms t seen = some (.changed d) ↔
    t.through f.completeThrough = true ∧
    ∃ s, Notifier.Formed f.deal f.votes t f.consent s ∧ t.through seen = true ∧
      Established .certain f ms s t seen d ∧
      (∀ q, Established .inclusive f ms s t seen q → d.through q = true) ∧
      Safe .inclusive f ms s t seen d := by
  unfold known
  cases t.through f.completeThrough <;> simp [agree_iff, record_iff]
  constructor
  · rintro ⟨⟨s,g,k,_,u,c⟩,z,w,_,h,_⟩
    have eq := same_signing (f := f) g w
    subst z
    exact ⟨s,g,k,h,u,c⟩
  · rintro ⟨s,g,k,h,u,c⟩
    exact ⟨⟨s,g,k,established_included h,u,c⟩,s,g,k,h,
      (fun q z => u q (established_included z)),fun m mh a => c m mh (included a)⟩



theorem justified {f ms t seen d} (h : known f ms t seen = some (.changed d)) :
    transfer f ms t = some (.changed d) := by
  obtain ⟨bound,s,g,k,w,u,c⟩ := (known_iff ..).mp h
  have first := (first_iff ..).mpr ⟨k,established_included w,u,c⟩
  apply (transfer_iff ..).mpr
  refine ⟨bound,s,g,?_,?_⟩
  · obtain ⟨m,mh,n,r,_,x,b,_,a⟩ := w
    exact ⟨m,mh,names_fact (v := .byDate seen) n,r,x,b,a⟩
  · rintro q ⟨m,mh,n,r,x,b,a⟩
    have incl : Admits .inclusive (.byDate seen) f m := fun y z => n y (names_fact z)
    exact (Notifier.correct first).2 q
      ⟨_,(letters_iff ..).mpr ⟨m,mh,incl,rfl⟩,(relevant_iff ..).mpr r,x,b,a⟩



theorem full_evidence (f ms t seen d) (time : t.through seen = true)
    (dates : ∀ s, Notifier.Formed f.deal f.votes t f.consent s →
      ∀ m ∈ ms, Admits .inclusive (.byDate seen) f m →
        Notifier.coherent f.rule f.deal s t seen (m.letter f.deal.ref.incoming) = true)
    (complete : ∀ s, Notifier.Formed f.deal f.votes t f.consent s →
      ∀ m ∈ ms, Relevant f s t m →
        m.established.through seen = true ∧
        ∀ p, Names .facts f.book m p → Names (.byDate seen) f.book m p) :
    known f ms t seen = some (.changed d) ↔ transfer f ms t = some (.changed d) := by
  refine ⟨justified,?_⟩
  intro act
  obtain ⟨bound,s,g,w,u⟩ := (transfer_iff ..).mp act
  apply (known_iff ..).mpr
  refine ⟨bound,s,g,time,?_,?_,?_⟩
  · obtain ⟨m,mh,n,r,x,b,a⟩ := w
    obtain ⟨e,z⟩ := complete s g m mh r
    have firm : Admits .certain (.byDate seen) f m := z _ n
    have ok := dates s g m mh (included firm)
    have about := (Notifier.tells_iff ..).mpr ((relevant_iff ..).mpr r)
    simp only [Notifier.coherent, about] at ok
    simp [Notice.letter,e,x] at ok
    exact ⟨m,mh,firm,r,e,x,b,ok.2.2,a⟩
  · rintro q ⟨m,mh,n,r,_,x,b,_,a⟩
    exact u q ⟨m,mh,(fun p y => n p ((complete s g m mh r).2 p y)),r,x,b,a⟩
  · intro m mh n
    refine ⟨dates s g m mh n,?_⟩
    intro r e
    rw [(complete s g m mh r).1] at e
    contradiction



def Outside (v : View) (b : Inventory) (ms : List Notice) (q : Person) :=
  ∀ m ∈ ms, ∀ c d, m.description = .indirect c → m.delivered = some d →
    ¬ Compatible v b d c q

theorem letters_add (j v f ms q) (h : Outside v f.book ms q) :
    letters j v {f with book := f.book.add q} ms = letters j v f ms := by
  have eq (m) (hm : m ∈ ms) :
      identify v (f.book.add q) m = identify v f.book m := by
    cases g : m.description with
    | named p => simp [identify,g]
    | indirect c =>
      cases k : m.delivered with
      | none => simp [identify,g,k]
      | some d => simp [identify,g,k,irrelevant v f.book d c q (h m hm c d g k)]
  unfold letters
  have same : ms.filter (takeNotice j v {f with book := f.book.add q}) =
      ms.filter (takeNotice j v f) := by
    clear h
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      have tail := ih (fun z hz => eq z (List.mem_cons_of_mem m hz))
      have hd : takeNotice j v {f with book := f.book.add q} m = takeNotice j v f m := by
        simp only [takeNotice, eq m (by simp)]
      simp only [List.filter, hd, tail]
  rw [same]

theorem transfer_add (f ms t q) (h : Outside .facts f.book ms q) :
    transfer {f with book := f.book.add q} ms t = transfer f ms t := by
  simp only [transfer, history, letters_add _ _ _ _ _ h]

theorem known_add (f ms t seen q) (h : Outside (.byDate seen) f.book ms q) :
    known {f with book := f.book.add q} ms t seen = known f ms t seen := by
  simp only [known, recordAt, letters_add _ _ _ _ _ h]

theorem twin_unresolved {b m c d x y} (desc : Notice.description m = .indirect c)
    (hit : m.delivered = some d) (hx : x ∈ b.people) (hy : y ∈ b.people)
    (ex : Compatible .facts b d c x) (ey : Compatible .facts b d c y) (ne : x ≠ y)
    (v : View) : identify v b m = none := by
  have fail : identify .facts b m = none := by
    simp [identify,desc,deliveryKnown,hit,twin hx hy ex ey ne]
  cases e : identify v b m with
  | none => rfl
  | some p =>
    have k := (identify_iff ..).mpr (names_fact ((identify_iff ..).mp e))
    rw [fail] at k
    contradiction



theorem gap {f : Dossier} {m : Notice} {t seen d}
    (bound : t.through f.completeThrough = true)
    (absent : identify .facts f.book m = none)
    (receipt : Notifier.read f.rule f.deal f.votes t seen f.consent
      [m.letter f.deal.ref.incoming] = some (.changed d)) :
    transfer f [m] t = some .unknown ∧ known f [m] t seen = some .unknown := by
  have noneAt : identify (.byDate seen) f.book m = none := by
    cases e : identify (.byDate seen) f.book m with
    | none => rfl
    | some p =>
      have k := (identify_iff ..).mpr (names_fact ((identify_iff ..).mp e))
      rw [absent] at k
      contradiction
  have a : history .inclusive f [m] t = some (.changed d) := by
    simp [history,letters,takeNotice,absent,Notifier.justified receipt]
  have b : recordAt .inclusive f [m] t seen = some (.changed d) := by
    simp [recordAt,letters,takeNotice,noneAt,receipt]
  have n : history .certain f [m] t ≠ some (.changed d) := by
    rw [Ne,history_iff]
    rintro ⟨s,_,⟨z,hz,h,_⟩,_⟩
    have eq : z = m := by simpa using hz
    subst z
    have k := (identify_iff .facts f.book m f.deal.ref.incoming).mpr h
    rw [absent] at k
    contradiction
  have r : recordAt .certain f [m] t seen ≠ some (.changed d) := by
    rw [Ne,record_iff]
    rintro ⟨s,_,_,⟨z,hz,h,_⟩,_⟩
    have eq : z = m := by simpa using hz
    subst z
    have k := (identify_iff (.byDate seen) f.book m f.deal.ref.incoming).mpr h
    rw [noneAt] at k
    contradiction
  simp [transfer,known,bound,a,b,agree,n,r]




theorem at_receipt {f : Dossier} {m : Notice} {c : Clues} {s t d : Moment}
    (bound : t.through f.completeThrough = true)
    (formed : Notifier.Formed f.deal f.votes t f.consent s)
    (about : Relevant f s t m) (desc : m.description = .indirect c)
    (hit : m.delivered = some d) (sent : m.sent.through d = true)
    (due : d.through t = true) (seen : Moment) :
    (transfer f [m] t = some (.changed d) ↔
      Identifies .facts f.book d c f.deal.ref.incoming) ∧
    (known f [m] t seen = some (.changed d) ↔
      t.through seen = true ∧ d.through m.established = true ∧
      m.established.through seen = true ∧
      Identifies (.byDate seen) f.book d c f.deal.ref.incoming) := by
  rw [transfer_iff, known_iff]
  have narrow (v) :
      Admits .certain v f m ↔
        deliveryKnown v m = true ∧ Identifies v f.book d c f.deal.ref.incoming := by
    cases v <;> simp [Admits, Names, desc, hit, deliveryKnown]
  have same (z : Notice) (h : z ∈ [m]) : z = m := by simpa using h
  have least {z q} (hz : z ∈ [m]) (e : z.delivered = some q) : d.through q = true := by
    rw [same z hz, hit] at e
    rw [Option.some.inj e]
    simp [Moment.through_iff]
  constructor
  · constructor
    · rintro ⟨_,_,_,⟨z,hz,a,_⟩,_⟩
      rw [same z hz] at a
      exact ((narrow .facts).mp a).2
    · intro who
      refine ⟨bound,s,formed,⟨m,by simp,(narrow _).mpr ⟨rfl,who⟩,about,hit,sent,due⟩,?_⟩
      rintro q ⟨z,hz,_,_,e,_⟩
      exact least hz e
  · constructor
    · rintro ⟨_,_,_,k,⟨z,hz,a,_,e,_,_,r,_⟩,_⟩
      have eq := same z hz
      subst z
      exact ⟨k,r,e,((narrow _).mp a).2⟩
    · rintro ⟨k,r,e,who⟩
      refine ⟨bound,s,formed,k,⟨m,by simp,(narrow _).mpr ⟨e,who⟩,about,e,hit,sent,r,due⟩,?_,?_⟩
      · rintro q ⟨z,hz,_,_,_,a,_⟩
        exact least hz a
      · intro z hz _
        rw [same z hz]
        have order : m.sent.through m.established = true := by
          simp only [Moment.through_iff] at sent r ⊢
          omega
        simp [Notifier.coherent, Notice.letter, hit, sent, order, r, e]

end Dogma.NotifierClue
