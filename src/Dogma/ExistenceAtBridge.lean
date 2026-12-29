import Dogma.ExistenceAtTransfer
import Dogma.CessionFutureWindow

set_option autoImplicit false
namespace Dogma.Cession.ExistenceAt
open Prospect




def cash (p : Item Delivery) : Entry := ⟨p.uid,p.deal,p.time,.pay p.what⟩

def query (a : Agreement) (x : Sale) (t seen : Moment) : Query :=
  ⟨a,TermsAt.identify x.right,t,seen⟩

def direct (x : Sale) (seen : Moment) (ps : Live.Payments) : Book :=
  {closed := some (TermsAt.identify x.right,seen), births := [x],
   journal := ps.map fun p => (x.right.b.source,cash p)}

theorem cut (a x t seen ps) (h : Live.Valid a x t seen ps) :
    entries (query a x t seen) (direct x seen ps) =
      (ps.filter fun p => p.time.through t).map cash := by
  have all := h.2.2.2.2.2.2.2
  clear h
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun u m => all u (List.mem_cons_of_mem p m))
    obtain ⟨_,ne,_,ok⟩ := all p (List.mem_cons_self ..)
    simp only [entries,query,direct,List.map_cons,List.filter_cons,TermsAt.identify,
      cash,keyOf,debtorOf,beq_self_eq_true,Bool.true_and] at tail ⊢
    cases e : p.time.through t with
    | false => simp only [Bool.and_false,Bool.false_eq_true,if_false,tail]
    | true =>
      have prior : p.time.earlier t = true := by simpa [Moment.through,ne] using e
      obtain ⟨_,d,k,⟨give,_⟩,_⟩ := ok prior
      simp only [d,k,← give,beq_self_eq_true,Bool.and_true,if_true,List.map_cons,tail]
      simp only [cash,d]

theorem ordered (ps : Live.Payments) (h : Trace.Admissible ps) :
    Trace.Admissible (ps.map cash) := by
  induction h with
  | nil => exact .nil
  | cons a es _ sep ih =>
    refine .cons _ _ ih ?_
    intro e m
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
    exact sep p i



theorem payments (box : Mail.Box) (r : Right) (t : Moment) (ps : Live.Payments)
    (proper : ∀ p ∈ ps, p.time.through t = true → Qualifies r.b p)
    (s : Mail.State) (first : s.first = r.b.creditor) (hist : s.history = [])
    (same : s.current = {r with b := {r.b with units := s.current.b.units}}) :
    ∃ z, Mail.History box s ((ps.filter fun p => p.time.through t).map cash) z ∧
      z.current.b.creditor = r.b.creditor ∧ z.current.b.units = s.current.b.units - volume r.b t ps := by
  induction ps generalizing s with
  | nil =>
    have c := congrArg (fun a : Right => a.b.creditor) same
    exact ⟨s,.empty _,c,rfl⟩
  | cons p ps ih =>
    have tail := ih (fun u i => proper u (List.mem_cons_of_mem _ i))
    rw [List.filter_cons,volume]
    by_cases time : p.time.through t = true
    · have ok := proper p (List.mem_cons_self ..) time
      have good := (direct_iff ..).mpr ok
      have d := ok.1
      have toC : p.what.recipient = r.b.creditor := ok.2.2.1.2.1.symm
      have ident : s.current.b.creditor = r.b.creditor :=
        by rw [same]
      have loc : s.current.b.deal = r.b.deal := by rw [same]
      have certain : Mail.uncertain box s p.time p.what.recipient = false := by
        rw [Mail.determined]
        exact ⟨by simp [hist],.inl (toC.trans ident.symm)⟩
      have step : Mail.next box s (cash p) = some (Mail.consume box s p) := by
        simp [Mail.next,cash,← d,loc,certain]
      have rem : (Mail.consume box s p).current.b.units = s.current.b.units - p.what.units := by
        have participant : Mail.participant s p = true := by
          rw [Mail.participant,same]
          simpa [Bond.direct,toC] using good
        have target : Mail.addressee box s p = true := by simp [Mail.addressee,ident,toC]
        simp only [Mail.consume,Mail.discharge,participant,target,Bool.and_true,if_true]
        omega
      have shape : (Mail.consume box s p).current =
          {r with b := {r.b with units := (Mail.consume box s p).current.b.units}} := by
        simp only [Mail.consume]
        rw [same]
      obtain ⟨z,a,c,n⟩ := tail (Mail.consume box s p) first hist shape
      rw [if_pos time,List.map_cons,if_pos ⟨time,good⟩]
      exact ⟨z,.add _ _ _ _ _ step a,c,by omega⟩
    rw [if_neg time,if_neg (fun k => time k.1),Nat.zero_add]
    exact tail s first hist same

theorem fromLive {a x t seen ps z} (h : Live.assess a x t seen ps = some z)
    (kind : x.right.char = .ordinary) :
    ∃ s, Accounted (query a x t seen) (direct x seen ps) x s ∧
      s.current.b.creditor = a.seller ∧ s.current.b.units = z.openAmount := by
  obtain ⟨valid,bal⟩ := (Live.checked ..).mp h
  have eq := (balance_iff ..).mpr bal
  obtain ⟨date,le,_,_,within,money,order,all⟩ := valid
  obtain ⟨_,_,ne,n,who,_⟩ := within
  have before (p) (i : p ∈ ps) (e : p.time.through t = true) : p.time.earlier t = true := by
    simpa [Moment.through,(all p i).2.1] using e
  have right (p) (i : p ∈ ps) (e : p.time.through t = true) :=
    (all p i).2.2.2 (before p i e)
  obtain ⟨s,k,w,u⟩ := payments (direct x seen ps).box x.right t ps
    (fun p i e => (right p i e).2) (Mail.beginAt x.right) rfl rfl rfl
  have cutEq := cut a x t seen ps ((Live.checked ..).mp h).1
  refine ⟨s,⟨⟨⟨seen,rfl,le,by simp [query,Moment.through]⟩,?_,kind,money,n,Ne.symm ne,
      cutEq.symm ▸ ordered _ (Trace.ordered_subset order _),?_,cutEq.symm ▸ k⟩,rfl⟩,
      w.trans who.symm,by rw [← eq]; exact u⟩
  · simp [births,stock,direct,query,(never_early _ _ _ _ date).1]
  rw [cutEq]
  intro e m
  obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,d⟩ := List.mem_filter.mp i
  exact ⟨(all p j).1,(right p j d).1,before p j d⟩

theorem sameAmount {a x t seen ps z} (h : Live.assess a x t seen ps = some z)
    (kind : x.right.char = .ordinary) :
    amount (query a x t seen) (direct x seen ps) = some z.openAmount := by
  obtain ⟨s,k,_,n⟩ := fromLive h kind
  rw [amount,(observe_iff _ _ (.account x s)).mpr k,← n]; rfl

theorem eligible {a x t seen ps z} (h : Live.assess a x t seen ps = some z)
    (kind : x.right.char = .ordinary) (g : Grant) :
    (∃ after, transfer (query a x t seen) (direct x seen ps) g = .sent after) ↔
    0 < z.openAmount ∧ Scoped (query a x t seen) x g ∧ Active (query a x t seen) g := by
  obtain ⟨s,k,w,n⟩ := fromLive h kind
  have date := ((Live.checked ..).mp h).1.1
  rw [possible]
  constructor
  · rintro ⟨y,u,⟨⟨i,p,_⟩,_,scope⟩,live⟩
    have eq := Option.some.inj (((observe_iff _ _ (.account y u)).mpr i).symm.trans
      ((observe_iff _ _ (.account x s)).mpr k))
    cases eq
    exact ⟨n ▸ p,scope,live⟩
  rintro ⟨p,scope,live⟩
  exact ⟨x,s,⟨⟨k,n.symm ▸ p,w⟩,(window_iff ..).mp date,scope⟩,live⟩


theorem oldPass {a x t seen ps z} (h : Live.assess a x t seen ps = some z)
    (kind : x.right.char = .ordinary) :
    (∃ u, Live.pass a x t seen ps true = some u) ↔ 0 < z.openAmount := by
  constructor
  · rintro ⟨u,j⟩
    obtain ⟨v,k,_,n,_⟩ := Live.carries j
    cases Option.some.inj (k.symm.trans h); exact n
  intro n
  obtain ⟨⟨date,le,diff,buyer,within,_⟩,_⟩ := (Live.checked ..).mp h
  obtain ⟨_,_,ne,_,who,_⟩ := within
  change a.seller = x.right.b.creditor at who
  let y := Live.remaining x z
  let d : Description := {seller := a.seller,key := some (ref x)}
  let u : Outcome := ⟨⟨a.seller,x.born⟩,⟨a.buyer,t⟩,
    splitAt y.right (move a y t) y.right.b.units⟩
  have schedule : whenAt a y y.born = some t := date
  have stockY : stock [y] t = [y] := by
    simp [stock,(never_early _ _ _ _ schedule).1]
  have covered : Within d y := by
    simp [Within,d,y,Live.remaining,ref,ne,n,who]
  have chosen : Selected d (stock [y] t) y .one t seen := by
    rw [stockY]
    refine ⟨by simp [d],?_,by simp,covered,.inr (.inl ⟨rfl,?_⟩)⟩
    · have c := (covers_iff ..).mpr covered
      simp [selected,c]
      exact .cons (by simp) .nil
    intro w m _
    simpa [eq_comm] using m
  refine ⟨u, (Option.bind_eq_some ..).mpr ⟨z,h,?_⟩⟩
  apply (indexed_iff ..).mpr
  refine ⟨.cons (by simp) .nil,(snapshot_iff ..).mpr ⟨t,schedule,rfl,le,rfl,chosen,?_,rfl,rfl⟩⟩
  have self : t.through t = true := by simp [Moment.through]
  have source : Matches y.right (move a y t) :=
    ⟨rfl,rfl,rfl,who.symm,diff,Ne.symm buyer,by rw [show (move a y t).old = a.seller from rfl,who]; exact ne⟩
  refine ⟨⟨_,rfl,self,self⟩,self,source,n,kind,⟨rfl,rfl,rfl,rfl⟩,?_,rfl,?_⟩
  · change 0 < min z.openAmount z.openAmount
    simpa using n
  change Split y.right (move a y t) (min y.right.b.units y.right.b.units) u.part
  rw [Nat.min_self]
  exact (split_iff ..).mp rfl



theorem compatible {a x t seen ps z} (h : Live.assess a x t seen ps = some z)
    (kind : x.right.char = .ordinary) (g : Grant) :
    ((∃ after, transfer (query a x t seen) (direct x seen ps) g = .sent after) ↔
      ∃ u, Live.pass a x t seen ps true = some u) ↔
    z.openAmount = 0 ∨ (Scoped (query a x t seen) x g ∧ Active (query a x t seen) g) := by
  rw [eligible h kind,oldPass h kind]
  by_cases n : z.openAmount = 0
  · simp [n]
  simp [Nat.pos_of_ne_zero n,n]


theorem samePass {a x t seen ps z} (h : Live.assess a x t seen ps = some z)
    (kind : x.right.char = .ordinary) (g : Grant)
    (ok : Scoped (query a x t seen) x g ∧ Active (query a x t seen) g) (n : Nat) :
    (∃ after, transfer (query a x t seen) (direct x seen ps) g = .sent after ∧
      after.current.b.units = n) ↔
    (∃ u, Live.pass a x t seen ps true = some u ∧ u.acquired = ⟨a.buyer,t⟩ ∧
      u.part.acquired.b.units = n) := by
  have eq := (compatible h kind g).mpr (.inr ok)
  have prior (u) (j : Live.pass a x t seen ps true = some u) :
      u.acquired = ⟨a.buyer,t⟩ ∧ u.part.acquired.b.units = z.openAmount := by
    obtain ⟨v,k,r,_,_,i⟩ := Live.carries j
    cases Option.some.inj (k.symm.trans h); exact ⟨i,r⟩
  have later (s) (j : transfer (query a x t seen) (direct x seen ps) g = .sent s) :
      s.current.b.units = z.openAmount := by
    obtain ⟨y,r,⟨⟨acc,_,_⟩,_⟩,_,rfl⟩ := (sent_iff ..).mp j
    have m := sameAmount h kind
    rw [amount,(observe_iff _ _ (.account y r)).mpr acc] at m
    exact Option.some.inj m
  constructor
  · rintro ⟨s,j,rfl⟩
    obtain ⟨u,k⟩ := eq.mp ⟨s,j⟩
    exact ⟨u,k,(prior u k).1,(prior u k).2.trans (later s j).symm⟩
  rintro ⟨u,k,_,rfl⟩
  obtain ⟨s,j⟩ := eq.mpr ⟨u,k⟩
  exact ⟨s,j,(later s j).trans (prior u k).2.symm⟩




def condition (q : Query) (b : Book) (minimum : Nat) : Warranty.Condition :=
  match amount q b with
  | none => .evidence
  | some n => Live.status ⟨0,n,0⟩ minimum

theorem short_iff (q b p k) : condition q b p = .short k ↔
    ∃ n, amount q b = some n ∧ 0 < n ∧ 0 < k ∧ k + n = p := by
  cases e : amount q b <;> simp [condition,e,Live.short]

theorem evidence_iff (q b p) : condition q b p = .evidence ↔ observe q b = none := by
  cases e : observe q b <;> simp [condition,amount,e,Live.status] <;>
    (repeat' split) <;> simp_all

theorem noRight_iff (q b p g) :
    condition q b p = .absent ↔ transfer q b g = .absent := by
  rw [absent_iff]
  cases e : amount q b <;> simp [condition,e,Live.status] <;>
    (repeat' split) <;> simp_all

theorem fits_iff (q b p) : condition q b p = .fits ↔
    ∃ n, amount q b = some n ∧ 0 < n ∧ p ≤ n := by
  cases e : amount q b <;> simp [condition,e,Live.status] <;>
    (repeat' split) <;> simp_all <;> omega



theorem day_iff (q b) (i : Warranty.Inventory) (mode : i.duration = .existing)
    (same : i.switchDay = q.point.day) (seen : q.point.day ≤ q.seen.day)
    (closed : q.point.day ≤ i.complete) :
    Warranty.inspectOn .enumerated i q.seen.day = condition q b i.promised ↔
    ((∀ d, i.born = some d → q.point.day < d) ∧ amount q b = some 0) ∨
    ((∃ d, i.born = some d ∧ d ≤ q.point.day) ∧
      ∃ n, amount q b = some n ∧ 0 < n ∧ min n i.promised = min i.actual i.promised) := by
  simp only [Warranty.inspectOn,mode,same,if_neg (Nat.not_lt.mpr seen),Warranty.volume,
    if_neg (Nat.not_lt.mpr closed)]
  cases i.born <;> cases v : amount q b <;>
    simp [condition,v,Option.any,Live.status] <;> (repeat' split) <;> simp_all <;> omega




theorem aligned (q b) (i : Warranty.Inventory) (x : Sale)
    (mode : i.duration = .existing) (same : i.switchDay = q.point.day)
    (seen : q.point.day ≤ q.seen.day) (closed : q.point.day ≤ i.complete)
    (born : i.born = some x.born.day) (source : x ∈ b.births ∧ TermsAt.identify x.right = q.target)
    (one : ∀ y ∈ b.births, TermsAt.identify y.right = TermsAt.identify x.right → y = x)
    (actual : amount q b = some i.actual) :
    Warranty.inspectOn .enumerated i q.seen.day = condition q b i.promised ↔
      q.point.day < x.born.day ∨ (x.born.through q.point = true ∧ 0 < i.actual) := by
  have live (n : 0 < i.actual) : x.born.through q.point = true := by
    obtain ⟨y,s,k,_⟩ := (positive_iff _ _ _ n).mp actual
    have e := origin k.1
    have yx := one _ e.1 (e.2.2.trans source.2.symm)
    rw [← yx]; exact (origin k.1).2.1
  rw [day_iff q b i mode same seen closed]
  simp only [Moment.through_iff] at live ⊢
  simp [born,actual]
  omega




theorem excepted (q b g z) (sent : transfer q b g = .sent z)
    (i : Warranty.Inventory) (d : Nat) (kind : i.duration = .future d)
    (signing : i.switchDay = q.terms.agreed.day) :
    Warranty.inspectOn .enumerated i q.seen.day = .excepted ∧
    ∃ x s, Record q b x s ∧ Window q.terms x q.point ∧ 0 < z.current.b.units := by
  obtain ⟨x,s,⟨⟨⟨r,_⟩,n,_⟩,w,_⟩,_,rfl⟩ := (sent_iff ..).mp sent
  refine ⟨Warranty.notNow _ _ _ kind ?_,x,s,r,w,n⟩
  obtain ⟨u,_,a,c⟩ := r.1
  have h := w.1.2.2.1
  simp only [Moment.through_iff] at h a c
  omega



theorem onePayment {a x t seen p} (h : Live.Valid a x t seen [p])
    (kind : x.right.char = .ordinary) (before : p.time.earlier t = true) (g : Grant) :
    let q := query a x t seen
    let b := direct x seen [p]
    amount q b = some (x.right.b.units - p.what.units) ∧
    ((∃ z, transfer q b g = .sent z) ↔
      p.what.units < x.right.b.units ∧ Scoped q x g ∧ Active q g) := by
  have pay := ((h.2.2.2.2.2.2.2 p (List.mem_cons_self ..)).2.2.2 before).2
  have cutTime : p.time.through t = true := by simp [Moment.through,before]
  have old : Live.assess a x t seen [p] = some (settle x.right.b.units p.what.units) := by
    simp [Live.assess,Live.valid_iff,h,Dogma.balance,volume,cutTime,(direct_iff ..).mpr pay]
  refine ⟨sameAmount old kind,?_⟩
  rw [eligible old kind]
  simp only [settle]
  apply and_congr_left; intro _
  omega

theorem ignored (q b g) (r : Row)
    (out : r.1 ≠ q.target.source ∨ r.2.deal ≠ q.target.deal ∨
      keyOf r.2.what ≠ q.target.key ∨ debtorOf r.2.what ≠ q.target.debtor ∨
      q.point.earlier r.2.time = true) :
    let more := {b with journal := r :: b.journal}
    observe q more = observe q b ∧ transfer q more g = transfer q b g := by
  let more := {b with journal := r :: b.journal}
  have bad : ¬(r.1 = q.target.source ∧ r.2.deal = q.target.deal ∧
      keyOf r.2.what = q.target.key ∧ debtorOf r.2.what = q.target.debtor ∧ r.2.time.through q.point = true) := by
    rintro ⟨s,d,k,j,t⟩
    rcases out with a|a|a|a|a
    · exact a s
    · exact a d
    · exact a k
    · exact a j
    simp only [Moment.through_iff,Moment.before_iff] at a t
    omega
  have eq : entries q more = entries q b := by
    simp [entries,more,List.filter_cons,and_assoc,bad]
  have same : observe q more = observe q b := by
    simp only [observe,replay,coherent,termination,eq]
    rfl
  exact ⟨same,by change transfer q more g = _; rw [transfer,same]; rfl⟩

theorem incomplete (q b) (i : Warranty.Inventory) (mode : i.duration = .existing)
    (same : i.switchDay = q.point.day) (seen : q.point.day ≤ q.seen.day)
    (gap : i.complete < q.point.day) :
    Warranty.inspectOn .enumerated i q.seen.day = condition q b i.promised ↔
      observe q b = none := by
  rw [← evidence_iff q b i.promised]
  simp [Warranty.inspectOn,mode,same,Warranty.volume,gap,Nat.not_lt.mpr seen,eq_comm]




theorem birthBoundary (a : Agreement) (x : Sale) (t seen : Moment)
    (le : t.through seen = true) (kind : x.right.char = .ordinary)
    (money : onMoney x.right.b = true) (pos : 0 < x.right.b.units)
    (diff : x.right.b.debtor ≠ x.right.b.creditor) (g : Grant) :
    let q := query a x t seen
    let b := direct x seen []
    (amount q b = some x.right.b.units ↔ x.born.through t = true) ∧
    (transfer q b g = .absent ↔ t.earlier x.born = true) ∧
    ((∃ z, transfer q b g = .sent z) ↔
      x.born.through t = true ∧ x.right.b.creditor = a.seller ∧
      Window a x t ∧ Scoped q x g ∧ Active q g) := by
  intro q b
  have close : Closed q b := ⟨seen,rfl,le,by simp [q,query,Moment.through]⟩
  have time : t.earlier x.born = true ↔ ¬ x.born.through t = true := by
    simp only [Moment.before_iff,Moment.through_iff]; omega
  by_cases date : x.born.through t = true
  · have f : Accounted q b x (Mail.beginAt x.right) :=
      ⟨⟨close,by simp [births,q,query,b,direct,stock,date],kind,money,pos,diff,.nil,
         by simp [entries,b,direct],.empty _⟩,rfl⟩
    have amt := (positive_iff q b _ pos).mpr ⟨x,_,f,rfl⟩
    rw [onFacts f,absent_iff,time,amt]
    simp [q,query,Mail.beginAt,date,pos,Nat.ne_of_gt pos]
  have f : Missing q b := ⟨close,by simp [births,q,query,b,direct,stock,date],rfl,rfl⟩
  have missing := (observe_iff q b .unborn).mpr f
  have no : transfer q b g = .absent := by rw [transfer,missing]
  rw [time,no,(absent_iff ..).mp no]
  simp [date,Ne.symm (Nat.ne_of_gt pos)]



theorem listed {q : Query} {b : Book} {d complete ys}
    (h : Live.appeared q.terms d b.births q.point q.seen complete = some ys) (x : Sale) :
    x ∈ births q b ∧ Within d x ↔ x ∈ ys ∧ TermsAt.identify x.right = q.target := by
  rw [birth_iff,Live.listed h]
  simp only [and_assoc,and_left_comm,and_comm]

theorem futureListed {q : Query} {b : Book} {d complete ys}
    (h : Live.future q.terms d b.births q.point q.seen complete = some ys) (x : Sale) :
    x ∈ births q b ∧ Within d x ∧ q.terms.agreed.earlier x.born = true ↔
    x ∈ ys ∧ TermsAt.identify x.right = q.target := by
  rw [birth_iff,Live.window h]
  simp only [and_assoc,and_left_comm,and_comm]

end Dogma.Cession.ExistenceAt
