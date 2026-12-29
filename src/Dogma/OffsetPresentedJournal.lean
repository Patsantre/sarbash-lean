import Dogma.OffsetPresentedAct
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Offset.Register.Audit.Catalog.Presented



structure Case where
  s : Source
  p : Policy := {}
  social : Veto.Social := .either
  facts : Bool × Bool := (false,false)

def index (q : Case) := book q.s q.social q.facts

def withBars (q : Case) (f : Hearing.File) :=
  let g := caseFile f
  let w := Ban.terms (common q.s.entries q.s.bar) g
  {f with prohibited:=f.prohibited || Veto.reject q.social w g.d.notice.what q.facts}

def certificate (q : Case) (f : Hearing.File) :=
  let a := encode f.d.active
  let b := encode f.d.passive
  let t := (Dates.Roles.title b).asActive (basis q.s)
  recorded (index q) a f.bornActive && recorded (index q) t f.bornPassive

theorem certificate_iff (q f) :
    certificate q f=true ↔
    Dates.Roles.Filed (register q.s) (encode f.d.active) f.bornActive ∧
    f.d.active.permittedEarly=(basis q.s).special (bond f.d.active.b) f.d.active.term ∧
    Dates.Roles.Filed (register q.s) (encode f.d.passive) f.bornPassive := by
  simp only [certificate,Bool.and_eq_true,recorded_iff]
  let g := basis q.s
  let a := encode f.d.active
  let b := encode f.d.passive
  have ia := Dates.Roles.indexed g (register q.s) a f.bornActive
  have ib := Dates.Roles.indexed g (register q.s) b f.bornPassive
  change Recorded (Dates.Roles.register g (register q.s)) a f.bornActive ∧
      Recorded (Dates.Roles.register g (register q.s)) ((Dates.Roles.title b).asActive g) f.bornPassive ↔
    Dates.Roles.Filed (register q.s) a f.bornActive ∧
    a.permittedEarly=g.special a.b a.term ∧ Dates.Roles.Filed (register q.s) b f.bornPassive
  rw [ib]
  have eq (u : a.permittedEarly=g.special a.b a.term) :
      (Dates.Roles.title a).asActive g=a := by
    simp only [Dates.Roles.Title.asActive,Dates.Roles.title,←u]
  constructor
  · rintro ⟨ha,hb⟩
    have same : a.permittedEarly=g.special a.b a.term := by
      have entry := ha.1
      simp only [Dates.Roles.register] at entry
      cases look : (register q.s).rights a.b.key with
      | none => simp [look] at entry
      | some x =>
        simp only [look,Option.map,Option.some.injEq] at entry
        exact entry ▸ (rfl : (x.asActive g).permittedEarly=g.special (x.asActive g).b (x.asActive g).term)
    rw [eq same] at ia
    exact ⟨ia.mp ha,same,hb⟩
  rintro ⟨ha,same,hb⟩
  rw [eq same] at ia
  exact ⟨ia.mpr ha,hb⟩

def delivery (q : Case) (y : Ledger) (e : Event) (k who : Key) : Option Change := do
  if (verify q.s k).isSome then none else
  let c ← q.s.copies k
  let f ← q.s.acts c.act
  if certificate q f then present q.p y e who c (withBars q f) else none

def Warrant (q : Case) (y : Ledger) (e : Event) (k who i a b n : Key) :=
  ∃ c f o, q.s.copies k=some c ∧ q.s.acts c.act=some f ∧ checked f=true ∧
    c.act=f.d.notice.uid ∧ c.text=f.d.notice.what ∧ q.s.sheets k=some o ∧
    Mandate.dated (Mandate.expected f).sent o=Mandate.expected f ∧
    Dates.Roles.Filed (register q.s) (encode f.d.active) f.bornActive ∧
    f.d.active.permittedEarly=(basis q.s).special (bond f.d.active.b) f.d.active.term ∧
    Dates.Roles.Filed (register q.s) (encode f.d.passive) f.bornPassive ∧
    Basis q.p y e who c (withBars q f) i a b n

theorem warranted (q y e k who i a b n) :
    delivery q y e k who=some (.net i a b n) ↔ Warrant q y e k who i a b n := by
  constructor
  · intro ok
    cases ver : verify q.s k with
    | some h => simp [delivery,ver] at ok
    | none =>
      obtain ⟨c,f,o,cp,fd,ck,act,txt,z,w⟩ := (authentic ..).mp ver
      cases good : certificate q f with
      | false => simp [delivery,ver,cp,fd,good] at ok
      | true =>
        obtain ⟨a,b,g⟩ := (certificate_iff ..).mp good
        exact ⟨c,f,o,cp,fd,ck,act,txt,z,w,a,b,g,(present_iff ..).mp
          (by simpa [delivery,ver,cp,fd,good] using ok)⟩
  rintro ⟨c,f,o,cp,fd,ck,act,txt,z,w,ha,hg,hb,u⟩
  have ver := (authentic q.s k).mpr ⟨c,f,o,cp,fd,ck,act,txt,z,w⟩
  have good := (certificate_iff q f).mpr ⟨ha,hg,hb⟩
  simpa [delivery,ver,cp,fd,good] using (present_iff ..).mpr u

def propose (q : Case) (y : Ledger) (e : Event) :=
  match e.what with
  | .payment m => cash (index q) y (action e) (payment e.deal m)
  | .delivery k who => delivery q y e k who

def commit (q : Case) (y : Ledger) (e : Event) : Option Change := do
  let c ← propose q y e
  if safe (index q) y c then some c else none

theorem commit_iff (q y e c) :
    commit q y e=some c ↔ propose q y e=some c ∧ safe (index q) y c=true := by
  cases h : propose q y e <;> simp [commit,h]
  rename_i a
  cases k : safe (index q) y a <;> simp [k]
  all_goals intro u; subst c; simp [k]

theorem net_iff (q y e k who i a b n) (msg : e.what=.delivery k who) :
    commit q y e=some (.net i a b n) ↔
    Warrant q y e k who i a b n ∧ y.seen i=false ∧ a≠b ∧
    Sound (index q) y a n ∧ Sound (index q) y b n := by
  simp [commit_iff,propose,msg,warranted,safe,within_iff,and_assoc]

theorem movement (q y e i a b n) (ok : commit q y e=some (.net i a b n)) :
    let z := apply y (.net i a b n)
    0<n ∧ a≠b ∧ y.seen i=false ∧ z.seen i=true ∧ z.money=y.money ∧
    z.offset a=y.offset a+n ∧ z.offset b=y.offset b+n ∧
    ∀ j, j≠a → j≠b → z.offset j=y.offset j := by
  have g := ((commit_iff ..).mp ok).2
  simp [safe,Bool.and_eq_true] at g
  have pos := ((within_iff ..).mp g.1.2).1
  simp [apply,pos,g.1.1.1,g.1.1.2]
  intro j x h; simp [x,h]
end Dogma.Offset.Register.Audit.Catalog.Presented
