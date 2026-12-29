import Dogma.IndemnityPass



set_option autoImplicit false
namespace Dogma.Indemnify.Title.Pass


structure Document where
  act : Act
  born : Moment
  deriving Repr, DecidableEq

def actorOK (c : Case) (d : Document) :=
  match c.file.terms.risk with
  | .vote who _ => d.act.actor == who
  | _ => true

theorem actor_iff (c d) : actorOK c d = true ↔
    ∀ who vote, c.file.terms.risk = .vote who vote → d.act.actor = who := by
  cases h : c.file.terms.risk <;> simp [actorOK,h]




def linked (c : Case) (d : Document) (xs : Payments) (n : Nat) :=
  let f := c.file
  sameCase f && actorOK c d &&
    Partial.admitted f d.act c.window xs (min n f.damage.gross) &&
    f.damage.since.through d.born && d.born.through f.original.terms.due &&
    (seen c.window xs).all fun x =>
      addressee f f.damage.gross x == .unrelated || d.born.through x.time

def Foundation (c : Case) (d : Document) (xs : Payments) :=
  let f := c.file
  sameCase f = true ∧ Established f d.act ∧
  (∀ who vote, f.terms.risk = .vote who vote → d.act.actor = who) ∧
  evidence f c.window xs = true ∧ 0 < f.original.b.units ∧
  f.damage.since.through d.born = true ∧ d.born.through f.original.terms.due = true ∧
  ∀ x ∈ seen c.window xs,
    addressee f f.damage.gross x = .unrelated ∨ d.born.through x.time = true

theorem linked_iff (c d xs b) (h : Ledger c xs b) :
    linked c d xs b.agreed = true ↔ Foundation c d xs := by
  have ord := (Trace.ordered_iff ..).mpr h.2.1.1
  have pos := h.1.1
  have loss := h.1.2.2.2.1
  simp only [directLoss, Bool.and_eq_true, decide_eq_true_eq] at loss
  have cap : 0 < min b.agreed c.file.damage.gross ∧
      min b.agreed c.file.damage.gross ≤ c.file.damage.gross := by omega
  simp only [linked, Partial.admitted, Bool.and_eq_true, actor_iff, refers_iff,
    ord, decide_eq_true_eq, cap, true_and, and_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, Foundation, and_assoc]
  constructor
  · rintro ⟨s,v,a,g,r,_,i,j,k⟩
    exact ⟨s,a,v,g,r,i,j,k⟩
  rintro ⟨s,a,v,g,r,i,j,k⟩
  have t : c.file.damage.since.through c.file.original.terms.due = true := by
    simp only [Moment.through_iff] at i j ⊢
    omega
  exact ⟨s,v,a,g,r,t,i,j,k⟩

def previous (c : Case) (p : Extent) (n : Nat) (es : Payments) :=
  Partial.walk c.file p n (start c.file) (seen c.window es)




def run (c : Case) (d : Document) (p : Extent) (es : Payments) (e : Item Delivery) :=
  (books c (es ++ [e])).map fun b =>
    let s := previous c p b.agreed es
    (b, if linked c d (es ++ [e]) b.agreed && e.time.through c.window.cut then
      assign c.file p (Partial.limit c.file b.agreed s e) s e else none)

def transfer (c d p es e) := (run c d p es e).bind Prod.snd

def Passage (c : Case) (d : Document) (p : Extent) (es : Payments) (e : Item Delivery)
    (b : Books) (z : Cession.Share) :=
  let f := c.file
  let s := previous c p b.agreed es
  let n := Partial.limit f b.agreed s e
  Ledger c (es ++ [e]) b ∧ Foundation c d (es ++ [e]) ∧
  e.time.through c.window.cut = true ∧ Qualifies (obligation f.terms b.agreed) e ∧
  0 < s.retained ∧ 0 < request p n s e ∧
  Cession.Split (prior f s) (source f p n s e).move (min s.retained (request p n s e)) z

theorem statement (c d p es e b) :
    (∃ t, run c d p es e = some (b,t)) ↔ Ledger c (es ++ [e]) b := by
  rw [← books_iff]
  cases h : books c (es ++ [e]) <;> simp [run,h]

theorem run_iff (c d p es e b z) :
    run c d p es e = some (b,some z) ↔ Passage c d p es e b z := by
  have aux : run c d p es e = some (b,some z) ↔
      books c (es ++ [e]) = some b ∧ linked c d (es ++ [e]) b.agreed = true ∧
      e.time.through c.window.cut = true ∧
      let s := previous c p b.agreed es
      assign c.file p (Partial.limit c.file b.agreed s e) s e = some z := by
    cases h : books c (es ++ [e]) with
    | none => simp [run,h]
    | some v =>
      by_cases eq : v = b
      · subst v
        simp only [run,h,Option.map,Option.some.injEq,Prod.mk.injEq,true_and,
          Defects.if_result,Bool.and_eq_true,and_assoc]
      simp [run,h,eq]
  rw [aux,books_iff]
  simp only [passes,Passage]
  constructor
  · rintro ⟨l,k,t,_,_,_,pay,_,r,q,x⟩
    rw [← direct_iff] at pay
    exact ⟨l,(linked_iff _ _ _ _ l).mp k,t,(direct_iff ..).mp pay,r,q,x⟩
  rintro ⟨l,k,t,pay,r,q,x⟩
  have sl := k.2.2.2.1
  simp only [evidence,Bool.and_eq_true,and_assoc] at sl
  have a := (direct_iff ..).mpr pay
  have since := l.2.1.2 e (List.mem_append_of_mem_right _ (List.mem_cons_self ..))
    ((direct_iff ..).mp a)
  exact ⟨l,(linked_iff _ _ _ _ l).mpr k,t,k.1,k.2.1.2.2.2.2.2.2,sl.1,
    (direct_iff ..).mp a,since,r,q,x⟩

theorem transfer_iff (c d p es e z) :
    transfer c d p es e = some z ↔ ∃ b, Passage c d p es e b z := by
  simp only [transfer,Option.bind_eq_some,← run_iff]
  constructor
  · rintro ⟨⟨b,t⟩,h,eq⟩
    change t = some z at eq
    exact ⟨b,eq ▸ h⟩
  exact fun ⟨b,h⟩ => ⟨(b,some z),h,rfl⟩

theorem noDuty (c d p es e) (h : duty c = none) :
    run c d p es e = none ∧ transfer c d p es e = none := by
  simp [transfer,run,books,h]

theorem refused (c d p es e b) (h : books c (es ++ [e]) = some b) :
    run c d p es e = some (b,none) ↔ ¬ ∃ z, Passage c d p es e b z := by
  obtain ⟨t,r⟩ := (statement c d p es e b).mpr ((books_iff ..).mp h)
  cases t <;> simp [← run_iff,r]



theorem triangle (c d p es e b z) (h : run c d p es e = some (b,some z)) :
    let f := c.file
    let s := previous c p b.agreed es
    e.what.giver = provider f ∧ e.what.recipient = victim f ∧
    e.what.forKey = f.terms.duty ∧ d.act.victim = victim f ∧
    d.act.actor ≠ provider f ∧ d.act.actor ≠ victim f ∧
    d.act.unlawful = .yes ∧ d.born.through e.time = true ∧
    z.acquired.b.answer = ⟨provider f,d.act.actor,.doAct,.money f.terms.currency,z.acquired.b.units⟩ ∧
    z.acquired.b.key = d.act.claim ∧ z.acquired.b.basis = .injury ∧
    z.acquired.b.source = f.cause.key ∧ z.acquired.terms = f.original.terms ∧
    z.prior.b.creditor = victim f ∧ z.acquired.b.units + z.prior.b.units = s.retained ∧
    z.source = e.uid ∧ z.atDate = e.time := by
  intro f s
  obtain ⟨l,k,t,pay,_,_,x⟩ := (run_iff ..).mp h
  obtain ⟨to,fr,key,_⟩ := Indemnify.recipient _ _ _ pay
  obtain ⟨sc,act,_,_,_,_,_,time⟩ := k
  obtain ⟨_,a,v,id,_,unlawful,_⟩ := act
  obtain ⟨cr,neV,neP,_,obj,mode,_,base,_,_,_,_,src,_⟩ := (identity ..).mp sc
  have mem : e ∈ es ++ [e] := List.mem_append_of_mem_right _ (List.mem_cons_self ..)
  have direct := (direct_iff ..).mpr pay
  have side : addressee f f.damage.gross e = .coverage := (route ..).mpr
    ⟨l.2.1.2 e mem ((direct_iff ..).mp direct),(direct_iff ..).mp direct⟩
  have born := time e (List.mem_filter.mpr ⟨mem,t⟩)
  have units := (Cession.remains _ _ _ _ x (Nat.min_le_left ..)).1
  refine ⟨fr,to,key,v,by rwa [a],by rwa [a],unlawful,?_,?_,?_,?_,?_,?_,?_,units,x.2.2⟩
  · exact born.resolve_left (by rw [side]; decide)
  all_goals simp [x.2.1,x.1,prior,source,Bond.answer,f,cr,a,id,mode,obj,base,src]

end Dogma.Indemnify.Title.Pass
