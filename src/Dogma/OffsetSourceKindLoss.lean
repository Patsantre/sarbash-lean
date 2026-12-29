import Dogma.OffsetSourceKindEffect



set_option autoImplicit false
set_option maxHeartbeats 200000
namespace Dogma.Plural.Against.SourceKind
open Passive Timeline ShareBack
open Fraction
open Fraction.Insolvent
open Contract (Acceptance Deed)

structure Inside where
  own : Evidence
  complete : Evidence
  terms : Terms
  signatures : List Acceptance

def payment (x : Input) (i : Inside) (k : Moment) (n : Nat) : Entry :=
  ⟨x.q.a.loan,x.q.a.via,k,comparison x.q k n,i.own,i.terms⟩

def substitute (x : Input) (i : Inside) :=
  (occurred x).map fun u => payment x i u.1 u.2

def shares (x : Input) (i : Inside) :=
  (substitute x i).bind fun f => Cash.inspect f i.complete i.signatures



def follow (i : Inside) (d : Later.End) (c s : Moment) (p : Person) (f : Entry) := do
  let z ← Cash.inspect f i.complete i.signatures
  if Cash.clear {f with t:=c} i.signatures then
    let l ← Rational.check (Later.matter f d) c s p
    some (z,l)
  else none

def afterLoss (x : Input) (i : Inside) (d : Later.End) (s : Moment) (p : Person) :=
  (substitute x i).bind (follow i d x.q.t s p)

theorem substitution (x i f) : substitute x i=some f ↔
    ∃ k n,Effect x k n ∧ f=payment x i k n := by
  change (fun u : Moment × Nat => payment x i u.1 u.2) <$> occurred x=some f ↔ _
  rw [Option.map_eq_some]
  exact ⟨fun ⟨⟨k,n⟩,h,e⟩ => ⟨k,n,(occurrence ..).mp h,e.symm⟩,
    fun ⟨k,n,h,e⟩ => ⟨(k,n),(occurrence ..).mpr h,e.symm⟩⟩

theorem asPaid {x k n} (h : Effect x k n) (i d s p) :
    let f := payment x i k n
    shares x i=Cash.inspect f i.complete i.signatures ∧
    afterLoss x i d s p=follow i d x.q.t s p f ∧
    report f.b k f.steps=some (applied x.q).book ∧
    process f.b (start f.b) f.steps=(answer x.q).debt := by
  have eq := (substitution x i _).mpr ⟨k,n,h,rfl⟩
  exact ⟨by rw [shares,eq];rfl,by rw [afterLoss,eq];rfl,comparisonBooks h⟩



theorem sole_iff {x k n} (h : Effect x k n) :
    single x.q.a.loan (applied x.q).book x.q.a.via=true ↔
    (prior x.q).due=n ∧ n+byPerson x.q.a.via (prior x.q).credits=x.q.a.loan.file.face := by
  have a := h.1.1.2.2
  have b := (posted h).2.2.2.1
  have c := (posted h).2.2.1
  have le : n≤(prior x.q).due := by omega
  simp only [single,Bool.and_eq_true,beq_iff_eq,ready_iff,a.1,Parties.member_iff,a.2.1,true_and]
  have due : (applied x.q).book.due=0 ↔ (prior x.q).due=n := by omega
  rw [due,c]
  simp [credit,byPerson,Nat.min_eq_right le]

def Ordinary (x : Input) (i : Inside) (k : Moment) (n : Nat) :=
  let f := payment x i k n
  (prior x.q).due=n ∧ n+byPerson x.q.a.via (prior x.q).credits=x.q.a.loan.file.face ∧
  i.own=.yes ∧ effective f.b.file f.payer k (Cash.forActual f i.signatures).terms=some .ordinary ∧
  i.complete=.yes ∧
  (∀ a∈i.signatures,Cash.textInForce f i.signatures a.deed=false ∧
    Cash.clash f i.signatures a.deed=false) ∧
  ∀ e∈f.steps,Contract.insideTransfer f.b.file k e=false

def splitFor (x : Input) : Cash.Statement :=
  let g := x.q.a.loan.file
  let ids := g.group.payers.ids
  let people := ids.filter (fun a => a != x.q.a.via)
  let each : Ratio := ⟨g.face,ids.length⟩
  ⟨each,people,each,⟨g.face*people.length,ids.length⟩⟩

theorem inspect_iff {x k n} (h : Effect x k n) (i z) :
    Cash.inspect (payment x i k n) i.complete i.signatures=some z ↔
    Ordinary x i k n ∧ z=splitFor x := by
  have r := (comparisonBooks h).1
  have a := h.1.1.2.2
  have cash := h.1.1.1.2.1
  have ord := (Trace.ordered_iff ..).mpr (chronology h).1
  have b := (ready_iff ..).mpr a.1
  simp only [report,ord,b,Bool.and_self,if_true,Option.some.injEq] at r
  rw [Cash.money,←Fraction.usable]
  simp only [Ordinary,Fraction.readyAt,Cash.forActual,payment,ord,r,Bool.true_and,
    Bool.and_eq_true,beq_iff_eq,sole_iff h,cash,true_and,and_assoc]
  rfl

theorem shares_iff (x i z) : shares x i=some z ↔
    ∃ k n,Effect x k n ∧ Ordinary x i k n ∧ z=splitFor x := by
  rw [shares,Option.bind_eq_some]
  constructor
  · rintro ⟨f,u,b⟩
    obtain ⟨k,n,e,rfl⟩ := (substitution ..).mp u
    exact ⟨k,n,e,(inspect_iff e ..).mp b⟩
  · rintro ⟨k,n,e,a⟩
    exact ⟨_,(substitution ..).mpr ⟨k,n,e,rfl⟩,(inspect_iff e ..).mpr a⟩

theorem initialEffects {x i z} (h : shares x i=some z) :
    (∀ ps m,demand x.q.a.loan (applied x.q).book.due ps m=false) ∧
    (∀ ps m,demand x.q.a.loan (answer x.q).debt.due ps m=false) ∧
    (∀ p,p∈z.people ↔ p∈x.q.a.loan.file.group.payers.ids ∧ p≠x.q.a.via) ∧
    z.each=⟨x.q.a.loan.file.face,x.q.a.loan.file.group.payers.ids.length⟩ ∧
    z.ownPart=z.each ∧ 0<z.each.count ∧
    z.ownPart.total+z.together.total=x.q.a.loan.file.face*z.each.count := by
  obtain ⟨k,n,e,o,eq⟩ := (shares_iff ..).mp h
  have a := Cash.full ((inspect_iff e ..).mpr ⟨o,eq⟩)
  exact ⟨(release e).1.mp o.1,(release e).2 o.1,
    by simp [eq,splitFor,List.mem_filter],by rw [eq]; rfl,a.1,a.2.2.1,a.2.2.2.2.1⟩



theorem oldOutcome {x k n i} (e : Effect x k n) (o : Ordinary x i k n)
    (xs : Table) :
    let f := Cash.forActual (payment x i k n) i.signatures
    outcome x.q.a.loan x.q.a.via (applied x.q).book k f.terms=some (.costs xs) ↔
      ∃ a,(splitFor x).each.integer=some a ∧
        xs=others x.q.a.via (equalTable x.q.a.loan.file.group.payers.ids a) := by
  let f := Cash.forActual (payment x i k n) i.signatures
  have ok : Fraction.Basis f := ((Cash.money ..).mp ((inspect_iff e i _).mpr ⟨o,rfl⟩)).1
  have eq : Fraction.integerTable f=outcome x.q.a.loan x.q.a.via (applied x.q).book k f.terms := by
    have u := (sole_iff e).mpr ⟨o.1,o.2.1⟩
    change calculate x.q.a.loan x.q.a.via k (comparison x.q k n) i.own f.terms=_
    simp only [calculate,(comparisonBooks e).1,bind,Option.bind,u,o.2.2.1,outcome,
      Bool.not_true,Bool.false_eq_true,if_false,if_true]
  dsimp only
  rw [←eq]
  exact Fraction.old _ ok xs

def Figures (f : Entry) (d : Later.End) (c : Moment) (p : Person) (l : Rational.Outcome) :=
  let a := f.b.file.face
  let count := f.b.file.group.payers.ids.length
  let returned := receivedBack f c d.openFor
  l.gone=⟨a-returned*count,count⟩ ∧
  l.whole=⟨a-returned,count-1⟩ ∧
  Balances l.whole.total (receivedBack f c p*l.whole.count) l.parts

theorem figures_iff (f d c s p l) :
    Rational.check (Later.matter f d) c s p=some l ↔
      Rational.Eligible (Later.matter f d) c s p ∧ Figures f d c p l := by
  rw [Rational.due]
  apply and_congr_right
  intro a
  let m := Later.matter f d
  let y := Fraction.Risk.finalShare (Rational.base m).origin (Rational.failed m c)
  have count : y.count+1=(Fraction.ids f).length := (Rational.shared m c s a.1).2.2.2.1
  have eq : y=⟨f.b.file.face-receivedBack f c d.openFor,f.b.file.group.payers.ids.length-1⟩ := by
    have h : y.count=f.b.file.group.payers.ids.length-1 :=
      by change y.count+1=f.b.file.group.payers.ids.length at count; omega
    exact congrArg (Ratio.mk y.total) h
  constructor
  · rintro rfl
    exact ⟨rfl,eq,(settle_iff ..).mp rfl⟩
  · rintro ⟨u,v,w⟩
    have b := v.trans eq.symm
    have t := (settle_iff ..).mpr w
    change l=Rational.repay m c p y
    rw [←b]
    change l.gone=Rational.lost m c at u
    change l=⟨Rational.lost m c,l.whole,settle l.whole.total (receivedBack f c p*l.whole.count)⟩
    rw [t,← u]

def StillOrdinary (f : Entry) (i : Inside) (c : Moment) :=
  ∀ a∈i.signatures,Cash.textInForce {f with t:=c} i.signatures a.deed=false ∧
    Cash.clash {f with t:=c} i.signatures a.deed=false

theorem loss_iff (x i d s p z l) : afterLoss x i d s p=some (z,l) ↔
    ∃ k n, Effect x k n ∧ Ordinary x i k n ∧ z=splitFor x ∧
      let f := payment x i k n
      StillOrdinary f i x.q.t ∧ Rational.Eligible (Later.matter f d) x.q.t s p ∧
      Figures f d x.q.t p l := by
  simp only [afterLoss,Option.bind_eq_some,substitution]
  constructor
  · rintro ⟨_,⟨k,n,e,rfl⟩,a⟩
    rw [follow] at a
    obtain ⟨z',b,v⟩ := Option.bind_eq_some.mp a
    split at v <;> try contradiction
    rename_i yes
    obtain ⟨l',m,w⟩ := Option.bind_eq_some.mp v
    cases w
    obtain ⟨o,u⟩ := (inspect_iff e ..).mp b
    exact ⟨k,n,e,o,u,(Cash.clear_iff ..).mp yes,(figures_iff ..).mp m⟩
  · rintro ⟨k,n,e,o,u,g,t⟩
    refine ⟨_,⟨k,n,e,rfl⟩,?_⟩
    have y := (Cash.clear_iff ..).mpr g
    have w := (figures_iff ..).mpr t
    simp only [follow,(inspect_iff e ..).mpr ⟨o,u⟩,bind,Option.bind,y,if_true,w]



theorem lossEffects {x i d s p z l} (h : afterLoss x i d s p=some (z,l)) :
    shares x i=some z ∧ p∈z.people ∧ p≠d.openFor ∧
    (∀ ps m,demand x.q.a.loan (answer x.q).debt.due ps m=false) ∧
    0<l.whole.count ∧ l.whole.count+1=z.each.count ∧
    z.each.total*l.whole.count+l.gone.total=l.whole.total*z.each.count ∧
    ∃ k n,Effect x k n ∧
      let f := payment x i k n
      let m := Later.matter f d
      let y := (Rational.base m).origin
      let w := Rational.failed m x.q.t
      Risk.burden y w x.q.a.via=some l.whole ∧ Risk.claim y w x.q.a.via=none ∧
      (∀ j,Risk.burden y w j=some l.whole ↔ j∈x.q.a.loan.file.group.payers.ids ∧ j≠d.openFor) ∧
      l.gone.total+receivedBack f x.q.t d.openFor*z.each.count=z.each.total ∧
      l.whole.total+receivedBack f x.q.t d.openFor=z.each.total ∧
      l.parts.credited+(Rational.remains l).total=l.whole.total ∧
      l.parts.credited+l.parts.extra=receivedBack f x.q.t p*l.whole.count := by
  obtain ⟨k,n,e,o,rfl,_,g⟩ := (loss_iff ..).mp h
  have first := (shares_iff ..).mpr ⟨k,n,e,o,rfl⟩
  have init := initialEffects first
  have r := (figures_iff ..).mpr g
  obtain ⟨b,pos,num,total,lost,part,plus,_⟩ := Rational.receipt r
  obtain ⟨_,rfl⟩ := (Rational.due ..).mp r
  obtain ⟨own,no,_,_,_,_,_,sum⟩ := Rational.shared _ _ _ b.1
  have good := (Rational.clear _ _ _ b.1).2.2.1
  refine ⟨first,(init.2.2.1 p).mpr ⟨b.2.2.2.1,b.2.2.1⟩,b.2.2.2.2,init.2.1,
    pos,num,sum,k,n,e,own,no,?_,lost,total,part,plus⟩
  intro j
  rw [Risk.shares]
  exact ⟨fun a => ⟨a.2.1,a.2.2.1⟩,fun a => ⟨good,a.1,a.2,rfl⟩⟩



def general (own complete : Evidence) : Inside := ⟨own,complete,.ordinary,[]⟩

theorem sameLoss {x k n} (e : Effect x k n) (own : Evidence) (d : Later.End) (s p) :
    let i := general own d.fullLedger
    let f := payment x i k n
    (afterLoss x i d s p).map Prod.snd =
      Rational.check (Later.matter f d) x.q.t s p := by
  let i := general own d.fullLedger
  let f := payment x i k n
  let m := Later.matter f d
  change (afterLoss x i d s p).map Prod.snd=Rational.check m x.q.t s p
  rw [(asPaid e i d s p).2.1]
  change (follow i d x.q.t s p f).map Prod.snd=_
  cases l : Rational.check m x.q.t s p with
  | none =>
    cases b : Cash.inspect f i.complete i.signatures <;>
      simp only [follow,b,bind,Option.bind,show Cash.clear {f with t:=x.q.t} i.signatures=true from rfl,
        if_true,show Rational.check (Later.matter f d) x.q.t s p=none from l,Option.map]
  | some v =>
    obtain ⟨z,a⟩ := ((Rational.due ..).mp l).1.1.2.2.1
    have b : Cash.inspect f i.complete i.signatures=some z := a
    simp only [follow,b,bind,Option.bind,show Cash.clear {f with t:=x.q.t} i.signatures=true from rfl,
      if_true,show Rational.check (Later.matter f d) x.q.t s p=some v from l,Option.map]



theorem legacy {x} (a : Known x) (old : clean x.q=true) (i : Inside) :
    substitute x i=equivalent x.q i.own i.terms ∧
    shares x i=initialShares x.q i.own i.complete i.terms i.signatures := by
  have eq : substitute x i=equivalent x.q i.own i.terms := by
    have yes := (assessed ..).mpr ⟨a,rfl⟩
    have ok := (gives ..).mpr ⟨old,rfl⟩
    simp only [substitute,occurred,yes,equivalent,ok,bind,Option.bind]
    cases x.q.a.said.what.received with
    | none => rfl
    | some k =>
      cases (answer x.q).extinguished <;> simp [payment] <;> rfl
  exact ⟨eq,by rw [shares,eq];rfl⟩



def burden (x : Input) (i : Inside) (d : Later.End) (s : Moment) (p : Person) := do
  let f ← substitute x i
  let _ ← Cash.inspect f i.complete i.signatures
  let m := Later.matter f d
  if Cash.clear {f with t:=x.q.t} i.signatures && Rational.valid m x.q.t s then
    let u ← Risk.burden (Rational.base m).origin (Rational.failed m x.q.t) p
    some (Rational.lost m x.q.t,u)
  else none

theorem burden_iff (x i d s p g u) : burden x i d s p=some (g,u) ↔
    ∃ k n,Effect x k n ∧ Ordinary x i k n ∧
      let f := payment x i k n
      let m := Later.matter f d
      StillOrdinary f i x.q.t ∧ Rational.Closed m x.q.t s ∧
      p∈x.q.a.loan.file.group.payers.ids ∧ p≠d.openFor ∧
      g=Rational.lost m x.q.t ∧ u=Risk.finalShare (Rational.base m).origin (Rational.failed m x.q.t) := by
  simp only [burden,bind,Option.bind_eq_some,substitution]
  constructor
  · rintro ⟨_,⟨k,n,e,rfl⟩,_,b,h⟩
    split at h <;> try contradiction
    rename_i ok
    simp only [Bool.and_eq_true,Cash.clear_iff,Rational.exact] at ok
    obtain ⟨v,_,eq⟩ := Option.bind_eq_some.mp h
    cases eq
    rename_i hit
    obtain ⟨_,member,diff,eq⟩ := (Risk.shares ..).mp hit
    exact ⟨k,n,e,((inspect_iff e ..).mp b).1,ok.1,ok.2,member,diff,rfl,eq⟩
  · rintro ⟨k,n,e,o,a,b,y,t,rfl,rfl⟩
    refine ⟨_,⟨k,n,e,rfl⟩,_,(inspect_iff e ..).mpr ⟨o,rfl⟩,?_⟩
    rw [if_pos (Bool.and_eq_true .. |>.mpr ⟨(Cash.clear_iff ..).mpr a,(Rational.exact ..).mpr b⟩)]
    exact Option.bind_eq_some.mpr ⟨_,(Risk.shares ..).mpr
      ⟨(Rational.clear _ _ _ b).2.2.1,y,t,rfl⟩,rfl⟩

theorem sameBurden {x i d s p z l} (h : afterLoss x i d s p=some (z,l)) (j : Person) :
    burden x i d s j=some (l.gone,l.whole) ↔
    j∈x.q.a.loan.file.group.payers.ids ∧ j≠d.openFor := by
  rw [burden_iff]
  constructor
  · rintro ⟨_,_,_,_,_,_,m,v,_⟩
    exact ⟨m,v⟩
  · rintro ⟨m,v⟩
    obtain ⟨k,n,e,o,_,a,b⟩ := (loss_iff ..).mp h
    obtain ⟨c,rfl⟩ := (Rational.due ..).mp ((figures_iff ..).mpr b)
    exact ⟨k,n,e,o,a,c.1,m,v,rfl,rfl⟩

end Dogma.Plural.Against.SourceKind
