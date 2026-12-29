import Dogma.FutureWholeMethod




set_option autoImplicit false
namespace Dogma.Cession.Prospect.FutureDescription.Whole
open Individual Named.General.Sums



def scenarios (d : Document) (h : History) (a : Request) :=
  (options d h).map fun p => (p,title (view d h p.claim) p.limit a)

theorem scenarios_iff (d h a p s) :
    (p,s) ∈ scenarios d h a ↔ Match d h p ∧
      (∀ u, s = some u ↔ Transfer (view d h p.claim) p.limit a u) := by
  rw [scenarios,List.mem_map]
  constructor
  · rintro ⟨z,m,e⟩
    cases e
    exact ⟨(options_iff ..).mp m,fun _ => title_iff ..⟩
  rintro ⟨m,e⟩
  refine ⟨p,(options_iff ..).mpr m,?_⟩
  simp only [← title_iff] at e
  cases s with
  | some u => rw [← (e u).mp rfl]
  | none =>
    cases k : title (view d h p.claim) p.limit a with
    | none => rfl
    | some u => exact Option.noConfusion ((e u).mpr k)



def routes (d : Document) (h : History) (a : Request) : List (Pick × Outcome) :=
  if (subject d h).isSome then
    (options d h).filterMap fun p =>
      (title (view d h p.claim) p.limit a).map (Prod.mk p)
  else []

def Justified (d : Document) (h : History) (a : Request) (p : Pick) (u : Outcome) :=
  Clear d h ∧ Match d h p ∧ (∀ z, Match d h z → z.claim = p.claim) ∧
    Transfer (view d h p.claim) p.limit a u

theorem routes_iff (d h a p u) :
    (p,u) ∈ routes d h a ↔ Justified d h a p u := by
  constructor
  · unfold routes
    split
    · rename_i k
      intro v
      have someX : ∃ x, subject d h = some x := by
        cases s : subject d h <;> simp [s] at k ⊢
      obtain ⟨x,e⟩ := someX
      obtain ⟨b,_,agreeAll⟩ := (subject_iff ..).mp e
      obtain ⟨q,m,eq⟩ := (filter_mem ..).mp v
      cases t : title (view d h q.claim) q.limit a with
      | none => simp [t] at eq
      | some y =>
        have es : (q,y) = (p,u) := by simpa only [t,Option.map,Option.some.injEq] using eq
        cases es
        have f := (options_iff ..).mp m
        exact ⟨b,f,fun z g => (agreeAll z g).trans (agreeAll _ f).symm,(title_iff ..).mp t⟩
    simp
  rintro ⟨b,m,e,t⟩
  have k := (subject_iff ..).mpr ⟨b,⟨p,m⟩,e⟩
  simp only [routes,k,Option.isSome,if_true]
  exact (filter_mem ..).mpr ⟨p,(options_iff ..).mpr m,by rw [(title_iff ..).mpr t]; rfl⟩



theorem viaChoose (d h a p u q) (m : Match d h p)
    (v : Complies (view d h p.claim) p.limit q) :
    (p,u) ∈ routes d h a ↔
    subject d h = some p.claim ∧
    choose .strict q.method q.clause h.book a.cut h.seen a.permitted a.units = some (p.claim,u) := by
  rw [routes_iff,Justified,← title_iff,
    previousChoice _ _ q _ _ ⟨v.1,v.2.1⟩,subject_iff,Determines]
  constructor
  · rintro ⟨k,_,e,t⟩
    exact ⟨⟨k,⟨p,m⟩,e⟩,t⟩
  rintro ⟨⟨k,_,e⟩,t⟩
  exact ⟨k,m,e,t⟩


def Accounted (d : Document) (h : History) (a : Request) (x : Sale) (u : Outcome) :=
  let t := u.acquired.date
  whenAt d.terms x x.born = some t ∧
  change (Live.remaining x (basis h.book x t)).right (Live.convey d.terms x t a.units)
    a.cut a.permitted = some u.part ∧
  u.atStart = ⟨d.terms.seller,x.born⟩ ∧ u.acquired = ⟨d.terms.buyer,t⟩

theorem accounted (d h a p u) (v : Justified d h a p u) :
    Accounted d h a p.claim u := by
  obtain ⟨q,f,k,_,_,_,_,t,b,e⟩ := v.2.2.2
  have g : q.clause.terms = d.terms := sameAgreement _ _ _ f.1
  rw [g] at k b e
  unfold Live.convey at t
  rw [g] at t
  exact ⟨k,(change_iff ..).mpr t,b,e⟩

theorem accountUnique (d h a x u v) (k : Accounted d h a x u) (l : Accounted d h a x v) :
    u = v := by
  obtain ⟨b,c,f⟩ := u
  obtain ⟨b',c',f'⟩ := v
  obtain ⟨s,t,g,e⟩ := k
  obtain ⟨s',t',g',e'⟩ := l
  have time := Option.some.inj (s.symm.trans s')
  rw [← time] at t' e'
  have eb : b = b' := g.trans g'.symm
  have ef : f = f' := Option.some.inj (t.symm.trans t')
  have ec : c = c' := e.trans e'.symm
  rw [eb,ef,ec]


theorem compatible (d h a p z u v) (f : Justified d h a p u) (g : Justified d h a z v) :
    p.claim = z.claim ∧ u = v := by
  have eq := g.2.2.1 _ f.2.1
  have r := accounted _ _ _ _ _ f
  rw [eq] at r
  exact ⟨eq,accountUnique _ _ _ _ _ _ r (accounted _ _ _ _ _ g)⟩



def delivery (d : Document) (h : History) (a : Request) : Option (Sale × Outcome) :=
  match routes d h a with
  | [] => none
  | (p,u)::_ => some (p.claim,u)

theorem delivery_iff (d h a x u) :
    delivery d h a = some (x,u) ↔ ∃ p, p.claim = x ∧ Justified d h a p u := by
  cases l : routes d h a with
  | nil =>
    simp only [delivery,l,← routes_iff]
    simp [l]
  | cons y ys =>
    obtain ⟨z,v⟩ := y
    have m : Justified d h a z v := (routes_iff ..).mp (by rw [l]; exact .head _)
    simp only [delivery,l,Option.some.injEq]
    constructor
    · intro e
      cases e
      exact ⟨z,rfl,m⟩
    rintro ⟨p,rfl,n⟩
    obtain ⟨f,g⟩ := compatible _ _ _ _ _ _ _ m n
    exact Prod.ext f g

def exactDelivery (d : Document) (h : History) (a : Request) : Option (Moment × Sale × Outcome) := do
  let (t,_) ← selection d h
  let (x,u) ← delivery d h a
  pure (t,x,u)

theorem exactDelivery_iff (d h a t x u) :
    exactDelivery d h a = some (t,x,u) ↔
    (∃ r, Justified d h a ⟨r,t,x⟩ u) ∧ ∀ p, Match d h p → p.date = t := by
  constructor
  · unfold exactDelivery
    cases e : selection d h with
    | none => simp
    | some y =>
      obtain ⟨s,z⟩ := y
      cases f : delivery d h a with
      | none => simp
      | some y =>
        obtain ⟨k,v⟩ := y
        intro eq
        change some (s,k,v) = some (t,x,u) at eq
        cases eq
        obtain ⟨⟨r,b,j⟩,e',n⟩ := (delivery_iff ..).mp f
        have all := ((selection_iff ..).mp e).2.2
        have eb : b = t := all _ n.2.1
        change j = x at e'
        subst b j
        exact ⟨⟨_,n⟩,all⟩
  rintro ⟨⟨r,v⟩,all⟩
  have e := (selection_iff d h t x).mpr ⟨v.1,⟨r,v.2.1⟩,all⟩
  have k := (delivery_iff ..).mpr ⟨_,rfl,v⟩
  rw [exactDelivery,e,k]
  rfl

theorem beforeTransfer (d h a x u) (k : delivery d h a = some (x,u)) :
    let t := u.acquired.date
    let paid := volume x.right.b t h.book.cash
    let due := x.right.b.units - paid
    subject d h = some x ∧
    u.atStart = ⟨d.terms.seller,x.born⟩ ∧ u.acquired.party = d.terms.buyer ∧
    x.born.through t = true ∧ whenAt d.terms x x.born = some t ∧
    u.part.acquired = {x.right with b:={x.right.b with creditor:=d.terms.buyer,units:=min due a.units}} ∧
    u.part.prior = {x.right with b:={x.right.b with units:=due-min due a.units}} ∧
    paid + u.part.prior.b.units + u.part.acquired.b.units = x.right.b.units := by
  obtain ⟨p,rfl,g,m,f,v⟩ := (delivery_iff ..).mp k
  exact ⟨(subject_iff ..).mpr ⟨g,⟨p,m⟩,f⟩,holders _ _ _ _ ((title_iff ..).mpr v)⟩

theorem noChoice (d h a) (k : subject d h = none) :
    delivery d h a = none ∧ exactDelivery d h a = none := by
  have e : delivery d h a = none := by simp [delivery,routes,k]
  exact ⟨e,by unfold exactDelivery; rw [e]; cases selection d h <;> rfl⟩

theorem cannotCombine (d h p z) (a : Match d h p) (b : Match d h z)
    (ne : p.claim ≠ z.claim) (req : Request) : delivery d h req = none :=
  (noChoice _ _ _ (conflict d h p z a b ne).1).1


structure Report where
  due : Result Unit
  text : Result (Way × Words)
  sameSource : Bool
  complete : Bool
  localChecks : List (Query × Result Unit)
  alternatives : List (Pick × Option Outcome)
  localChecksClear : Bool
  object : Option Sale
  datedObject : Option (Moment × Sale)
  transfer : Option (Sale × Outcome)
  deriving Repr

def review (d : Document) (h : History) (a : Request) : Report :=
  ⟨Draft.rule (file d),read d,consistent d h,h.book.complete,trail d h,scenarios d h a,
    clear d h,subject d h,selection d h,delivery d h a⟩

end Dogma.Cession.Prospect.FutureDescription.Whole
