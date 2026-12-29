import Dogma.OffsetCatalog
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Register.Audit.Catalog
def tender (t : Foreign.Tender) : Foreign.Tender :=
  let p := t.frame
  let a := {p with principal:=bond p.principal,proposal:=wire p.proposal,
                   jobs:=p.jobs.map fun j => {j with debt:=code j.deal j.debt},
                   directions:=p.directions.map fun d => {d with what:={d.what with debt:=code d.deal d.what.debt}}}
  {t with frame:=a,
          threats:=t.threats.map fun h =>
            {h with claim:=code h.obligation.deal h.claim,obligation:=bond h.obligation,offer:=wire h.offer},
          partRules:=t.partRules.map fun r => {r with claim:=code p.principal.deal r.claim}}

def statement (f : Hearing.File) := words f.d.active.b.deal f.d.passive.b.deal
def caseFile (f : Hearing.File) : Hearing.File :=
  let d := f.d
  {f with d:={d with active:=encode d.active,passive:=encode d.passive,
                     notice:={d.notice with what:=statement f d.notice.what},
                     delegated:=d.delegated.map tender}}

def copyOf (f : Hearing.File) (c : Copy) : Copy :=
  {c with text:=statement f c.text}

theorem literal (f a b) : statement f a=statement f b ↔ a=b := by
  cases a;cases b;simp [statement,words,collision]

theorem time (f : Hearing.File) (v c e) :
    Hearing.point v (stamped (caseFile f) (copyOf f c) (action e)) (action e).time=
      Hearing.point v (stamped f c e) e.time := by
  rw [(eventTime e).2.1]
  cases k : v.mature <;> simp only [Hearing.point,Hearing.adjusted,k] <;> rfl

def checked (f : Hearing.File) :=
  let d := f.d
  let n := d.notice.what
  decide (d.notice.deal=d.passive.b.deal ∧ n.active=d.active.b.key ∧ n.passive=d.passive.b.key ∧
    id d.active.b≠id d.passive.b) &&
  (address .listed (caseFile f).d == address .listed f.d) &&
  (address .examples (caseFile f).d == address .examples f.d)

theorem designated (f : Hearing.File) (ok : checked f) :
    f.d.notice.deal=f.d.passive.b.deal ∧
    f.d.notice.what.active=f.d.active.b.key ∧ f.d.notice.what.passive=f.d.passive.b.key ∧
    serial f.d.active.b≠serial f.d.passive.b ∧
    ∀ v, address v (caseFile f).d = address v f.d := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨a,b,c,d⟩,u⟩,v⟩ := ok
  exact ⟨a,b,c,fun h => d ((distinct ..).mp h),fun r => by cases r;exact u;exact v⟩

structure Source where
  entries : List Entry
  acts : Key → Option Hearing.File
  copies : Key → Option Copy
  sheets : Key → Option Original
  trade : Early.Scope := .both
  bar : Bar := {}

def register (s : Source) : Dates.Roles.Index where
  rights := fun i => (find s.entries i).map fun e => titleOf e.right
  born := fun i => (find s.entries i).map Entry.born
  acts := fun i => (s.acts i).bind fun f => if checked f then some (caseFile f) else none
  copies := fun k => do
    let c ← s.copies k
    let f ← s.acts c.act
    some (copyOf f c)

def verify (s : Source) (k : Key) : Option Issue :=
  match s.copies k with
  | none => some (.absent k)
  | some c =>
    match s.acts c.act with
    | none => some (.absent k)
    | some f =>
      if !checked f || c.act≠f.d.notice.uid || c.text≠f.d.notice.what then some (.wrongText k)
      else Mandate.examine k (s.sheets k) f



def docs (s : Source) (k : Key) : Option Original := do
  if (verify s k).isSome then none else
  let c ← s.copies k
  let f ← s.acts c.act
  some (Mandate.expected (caseFile f))

theorem authentic (s k) :
    verify s k=none ↔
    ∃ c f o, s.copies k=some c ∧ s.acts c.act=some f ∧ checked f=true ∧
      c.act=f.d.notice.uid ∧ c.text=f.d.notice.what ∧ s.sheets k=some o ∧
      Mandate.dated (Mandate.expected f).sent o=Mandate.expected f := by
  cases h : s.copies k with
  | none => simp [verify,h]
  | some c =>
    cases z : s.acts c.act with
    | none => simp [verify,h,z]
    | some f =>
      simp only [verify,h,z]
      split
      · rename_i u
        simp at u
        rcases u with (u|u)|u <;> simp [u,z]
      rw [Mandate.examination]
      simp_all

theorem issued (s k w) (h : docs s k=some w) :
    ∃ c f o, s.copies k=some c ∧ s.acts c.act=some f ∧ checked f=true ∧
      c.act=f.d.notice.uid ∧ c.text=f.d.notice.what ∧ s.sheets k=some o ∧
      Mandate.dated (Mandate.expected f).sent o=Mandate.expected f ∧
      o.subject=matter f ∧ w=Mandate.expected (caseFile f) := by
  have a : verify s k=none := by
    cases eq : verify s k <;> simp_all [docs]
  obtain ⟨c,f,o,cp,act,yes,uid,txt,orig,chk⟩ := (authentic ..).mp a
  refine ⟨c,f,o,cp,act,yes,uid,txt,orig,chk,subjectAt f o chk,?_⟩
  simpa [docs,a,cp,act] using h.symm
theorem sameNotice (s k c f) (h : verify s k=none)
    (p : s.copies k=some c) (a : s.acts c.act=some f) :
    c.act=f.d.notice.uid ∧ c.text=f.d.notice.what := by
  obtain ⟨b,g,o,u,v,_,i,t,_⟩ := (authentic ..).mp h
  rw [p] at u
  cases u
  rw [a] at v
  cases v
  exact ⟨i,t⟩
end Dogma.Offset.Register.Audit.Catalog
