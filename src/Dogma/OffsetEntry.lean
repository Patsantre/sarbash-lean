import Dogma.OffsetMandate
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Offset.Register.Audit.Mandate
open Portions

def Founded (p : Policy) (s : Ledger) (e : Event) (c : Copy) (who : Person)
    (f : Hearing.File) (i a b : Key) (n : Nat) :=
  Served p s e c who f ∧ i=c.act ∧ a=f.d.active.b.key ∧ b=f.d.passive.b.key ∧
  Hearing.verdict p.law (stamped f c e) e.time=.yes ∧
  Portions.Valid p.volume (room s f.d.active) (room s f.d.passive) c.text.amount n

theorem net_iff (p s e c who f i a b n) :
    decideAct p s e c who f=some (.net i a b n) ↔ Founded p s e c who f i a b n := by
  simp only [Founded,←Portions.posted_iff,Served,decideAct]
  split
  · rename_i h
    constructor
    · intro k; contradiction
    · rintro ⟨⟨u,w,r,q,j,_⟩,_⟩;simp [u,w,r,q,j] at h
  rename_i ok
  simp at ok
  obtain ⟨u,w,r,q,j⟩ := ok
  simp only [and_iff_right u,and_iff_right w,and_iff_right r,and_iff_right q,and_iff_right j]
  by_cases dest : who=c.text.toParty
  · cases seen : s.seen c.act
    · by_cases rule : p.law.view.early=.whenReceived
      · cases h : Hearing.verdict p.law (stamped f c e) e.time <;>
          cases h' : volume p s c f <;>
          unfold stamped at h <;> unfold volume at h' <;>
          simp [dest,seen,rule,h,h',stamped,eq_comm]
      · simp [dest,seen,rule]
    · simp [seen,dest]
  · simp [dest]

theorem authority (p s e c who f i a b n) (ok : Founded p s e c who f i a b n) :
    Ground p.law.view.parties f.d (expected f).route ∧
    f.availableRight.allows true=true ∧ Hearing.Test p.law (stamped f c e) e.time true := by
  have allowed : (Hearing.verdict p.law (stamped f c e) e.time).allows true=true := by
    rw [ok.2.2.2.2.1]; rfl
  have law := (Hearing.possible ..).mp allowed
  exact ⟨(identifiedRoute ..).mpr law.2.2.2.2.2.1,law⟩

def Posting (g : Key → Option Original) (r : Registry) (p : Policy) (s : Ledger)
    (e : Event) (i a b : Key) (n : Nat) :=
  safe r s (.net i a b n)=true ∧
  ∃ k who c f u, e.what=.delivery k who ∧ r.copies k=some c ∧ r.acts c.act=some f ∧
    g k=some u ∧ dated (expected f).sent u=expected f ∧
    Recorded r f.d.active f.bornActive ∧ Recorded r f.d.passive f.bornPassive ∧
    Founded p s e c who f i a b n ∧
    Ground p.law.view.parties f.d (dated (expected f).sent u).route

theorem entry_iff (g r p s e i a b n) :
    row (.grounded g) r p s e=.ok ⟨e.uid,.net i a b n,none⟩ ↔ Posting g r p s e i a b n := by
  rw [row_iff,okRow]
  constructor
  · rintro ⟨att,⟨ok,safe⟩,_⟩
    cases k : e.what with
    | payment =>
      simp only [inspect,k,cash_iff] at ok
      obtain ⟨_,_,_,_,_,_,_,_,h⟩ := ok
      contradiction
    | delivery id who =>
      obtain ⟨c,f,u,paper,act,copy,eq⟩ := (matched r e id who g k).mp att
      simp only [inspect,k,delivered_iff] at ok
      obtain ⟨c',f',a',b',ra,rb,decision⟩ := ok
      cases Option.some.inj (a'.symm.trans paper)
      cases Option.some.inj (b'.symm.trans act)
      have leg := (net_iff ..).mp decision
      refine ⟨safe,id,who,_,_,u,k,paper,act,copy,eq,ra,rb,leg,?_⟩
      rw [eq]
      exact (authority _ _ _ _ _ _ _ _ _ _ leg).1
  rintro ⟨safe,id,who,c,f,u,type,paper,act,copy,eq,ra,rb,leg,_⟩
  refine ⟨(matched r e id who g type).mpr ⟨c,f,u,paper,act,copy,eq⟩,⟨?_,safe⟩,rfl,?_⟩
  · simp only [inspect,type,delivered_iff]
    exact ⟨c,f,paper,act,ra,rb,(net_iff ..).mpr leg⟩
  · simp [explain,type]
end Dogma.Offset.Register.Audit.Mandate
