import Dogma.PriorityOrder




set_option autoImplicit false
namespace Dogma.Destination.Order.Recheck

theorem splitRow (a : Share) (xs : List Share) (h : a ∈ xs) :
    ∃ pre post, xs=pre++a::post := by
  induction xs with
  | nil => cases h
  | cons z xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨[],xs,rfl⟩
    obtain ⟨pre,post,hp⟩ := ih m
    exact ⟨z::pre,post,by rw [hp];rfl⟩

theorem ordered {r d n p es v out}
    (path : PathOf r d n p es v out) (ord : r.path=Path.context)
    (un : Unique es) (first : First es v) :
    ∀ s ∈ out.rows, ∃ pre post, out.rows=pre++s::post ∧
        ∀ x ∈ es, Higher x s.entry → Share.mk x x.bond.units ∈ pre := by
  induction path with
  | zero => simp
  | halt => simp
  | done part | held part =>
    intro s hs
    obtain ⟨pre,post,hp⟩ := splitRow s _ hs
    exact ⟨pre,post,hp,fun x hx lt => False.elim ((frontRow part first s hs).2 x hx lt)⟩
  | @next _ p es v a xs q out part l _ _ ih =>
    intro s hs
    rcases Joint.append.mp hs with head|tail
    · obtain ⟨pre,post,hp⟩ := splitRow s _ hs
      exact ⟨pre,post,hp,fun x hx lt => False.elim ((frontRow part first s head).2 x hx lt)⟩
    have keep : Unique (unpaid es xs) := ((From.self un).filter _).unique
    obtain ⟨pre,post,hp,cond⟩ := ih keep (next _ _ _ _ ord) s tail
    refine ⟨xs++pre,post,?_,?_⟩
    · simp only [prepend,hp,List.append_assoc]
    intro x hx lt
    by_cases cut : ∃ z ∈ xs, z.entry.bond.key=x.bond.key
    · obtain ⟨z,u,k⟩ := cut
      have matchId := un.key (frontRow part first z u).1 hx k
      have eq : z=⟨x,x.bond.units⟩ := by
        rw [← matchId,← entire part l z u]
      exact Joint.append.mpr (Or.inl (eq ▸ u))
    have remain := (unpaid_iff es xs x).mpr ⟨hx,fun z m k => cut ⟨z,m,k⟩⟩
    exact Joint.append.mpr (Or.inr (cond x remain lt))

theorem earlierRows (r p es d) (o : r.path=Path.context) (i : r.isolatedTie=false) (ok : Pool p es) :
    ∀ s ∈ (report r p es .absent d).rows, ∃ pre post, (report r p es .absent d).rows=pre++s::post ∧
        ∀ x ∈ es, Higher x s.entry → Share.mk x x.bond.units ∈ pre :=
  ordered ((whole_report ..).mp rfl) o ok.2.2.1 (initial r p es d o i)

structure ClearDates (es : List Entry) : Prop where
  un : Unique es
  pos : ∀ x ∈ es, 0 < x.bond.units
  comparable : ∀ x ∈ es, ∀ y ∈ es, x.secured=y.secured → x.due.isSome=y.due.isSome
  diff : ∀ x ∈ es, ∀ y ∈ es, x.secured=y.secured → date x=date y → x=y

def Starts (es : List Entry) (v : Selection) :=
  ∃ a x, x ∈ es ∧ v=.target a [x]

theorem sameRank {es : List Entry} {x y : Entry} (u : x ∈ front es) (v : y ∈ front es) :
    x.secured=y.secured := by
  have a := (front_iff ..).mp u
  have b := (front_iff ..).mp v
  rw [Bool.eq_iff_iff]
  exact ⟨fun t => a.2 t y b.1,fun t => b.2 t x a.1⟩

theorem firstEntry (p : Payment) (r : Rule) (es : List Entry) (o : r.path=.context)
    (c : ClearDates es) (n : es ≠ []) : Starts es (fallback r p es usual) := by
  have present : front es ≠ [] := by
    unfold front
    split
    · rename_i hit
      obtain ⟨x,m,w⟩ := List.any_eq_true.mp hit
      have mm : x ∈ es.filter (fun e => !e.secured) := List.mem_filter.mpr ⟨m,w⟩
      intro e; rw [e] at mm; cases mm
    exact n
  obtain ⟨x,m⟩ := minimum _ present
  obtain ⟨u,v⟩ := (earliest_iff ..).mp m
  have hx := ((front_iff ..).mp u).1
  have solo : ∀ y ∈ earliest (front es), y=x := by
    intro y k
    obtain ⟨s,t⟩ := (earliest_iff ..).mp k
    exact c.diff y ((front_iff ..).mp s).1 x hx (sameRank s u) (Nat.le_antisymm (t _ u) (v _ s))
  have one : earliest (front es)=[x] := by
    have a : Unique (earliest (front es)) := ((From.self c.un).sec.filter _).unique
    generalize earliest (front es)=l at *
    cases l with
    | nil => cases m
    | cons y ys =>
      have yx := solo y (by simp)
      cases ys with
      | nil => rw [yx]
      | cons z zs =>
        have zx := solo z (by simp)
        cases a with | add dif _ => exact False.elim (dif z (by simp) (by rw [yx,zx]))
  by_cases len : (front es).length=1
  · have eq : front es = [x] := by
      cases e : front es with
      | nil => contradiction
      | cons a t =>
        rw [e,List.length_cons] at len
        have nil : t=[] := List.length_eq_zero.mp (by omega)
        subst t; simp [e] at u; rw [u]
    exact ⟨.unsecured,x,hx,(context_iff _ _ _ _ _ _ o).mpr ⟨rfl,rfl,.inl ⟨len,rfl,eq.symm⟩⟩⟩
  have ok : clock (front es)≠.mixed := by
    have mode (y) (k : y ∈ front es) := c.comparable y ((front_iff ..).mp k).1 x hx (sameRank k u)
    cases e : x.due.isSome
    · have q : clock (front es)=.births := (births_iff _ present).mpr (by
        intro y k; have z := (mode y k).trans e
        cases d : y.due <;> simp [d] at z ⊢)
      rw [q];decide
    · have q : clock (front es)=.terms := (terms_iff _).mpr (by
        intro y k; have z := (mode y k).trans e
        cases d : y.due <;> simp [d] at z ⊢)
      rw [q];decide
  exact ⟨singleton (clock (front es)),x,hx,(context_iff _ _ _ _ _ _ o).mpr
    ⟨rfl,rfl,.inr ⟨len,rfl,rfl,one.symm,fun h => (ok h).elim,by simp,.inl ⟨rfl,rfl⟩⟩⟩⟩

theorem nextEntry (p : Payment) (r : Rule) (es : List Entry) (o : r.path=.context)
    (c : ClearDates es) (n : es ≠ []) : Starts es (nextSelection r p es usual) := by
  unfold nextSelection
  split
  · rename_i x; split <;> exact ⟨.soleRemainder,x,by simp,rfl⟩
  · exact firstEntry p r es o c n

theorem pathComplete {r n p es v out}
    (path : PathOf r usual n p es v out) (o : r.path=.context) (re : r.recycle=true)
    (c : ClearDates es) (st : Starts es v) (under : p.units < principal es)
    (bound : es.length ≤ n) : out.unresolved=none ∧ out.held=0 := by
  induction path with
  | zero =>
    obtain ⟨_,x,h,_⟩ := st
    rw [List.length_eq_zero.mp (Nat.eq_zero_of_le_zero bound)] at h
    cases h
  | @halt _ p es v h issue =>
    obtain ⟨a,x,m,rfl⟩ := st
    rcases issue with bad|⟨a',ys,e,none,_⟩
    · cases bad
    cases e
    refine (none ⟨[⟨x,min p.units (principal [x])⟩],?_,Nat.min_le_right _ _,?_⟩).elim
    · simpa [principal] using c.pos x m
    · exact .cons (by simp [principal]) .nil
  | done => exact ⟨rfl,rfl⟩
  | held _ _ no => simp [re] at no
  | @next _ p es v a xs q out part l _ _ ih =>
    obtain ⟨a',x,m,rfl⟩ := st
    obtain ⟨ys,same,g,u⟩ := part
    cases same
    have fm := full_cost _ _ _ ((divide_iff ..).mpr g)
    have sub : From es (xs.map Share.entry) := by
      rw [fm.2.1]
      exact ⟨by simp [m],.add (by simp) .nil⟩
    obtain ⟨vol,len⟩ := Length.removeMany es xs c.un sub
    rw [fm.2.1] at vol
    have remains : q < principal (unpaid es xs) := by omega
    have one : xs.length = 1 := by simpa using congrArg List.length fm.2.1
    have n : unpaid es xs ≠ [] := by intro k; rw [k,principal] at remains;omega
    have z := (From.self c.un).filter (fun e => !xs.any (fun y => y.entry.bond.key==e.bond.key))
    have a : ClearDates (unpaid es xs) :=
      ⟨z.unique,fun y h => c.pos y (z.subset y h),
       fun y h e k => c.comparable y (z.subset y h) e (z.subset e k),
       fun y h e k => c.diff y (z.subset y h) e (z.subset e k)⟩
    exact ih a (nextEntry _ _ _ o a n) remains (by omega)

theorem allocation (p : Payment) (es : List Entry) (r : Rule)
    (o : r.path=.context) (re : r.recycle=true) (ti : r.isolatedTie=false)
    (c : ClearDates es) (q : enoughToAsk p es=true) :
    (report r p es .absent usual).unresolved=none ∧ (report r p es .absent usual).held=0 := by
  have under := ((applies_iff ..).mp q).2.2
  have n : es ≠ [] := by intro h; rw [h,principal] at under; omega
  have e : select r p es .absent usual=fallback r p es usual := by
    have h : consistent .absent usual=true := rfl
    simp [select,h,priority,q,ti,assignment]
  exact pathComplete ((whole_report ..).mp rfl) o re c (by rw [e]; exact firstEntry p r es o c n)
    under (Nat.le_refl _)

end Dogma.Destination.Order.Recheck
