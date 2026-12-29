import Dogma.OffsetLocalTrace
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Register.Audit.Catalog
theorem different (p s e c who f i n) :
    decideAct p s e c who f≠some (.paid i n) := by
  unfold decideAct
  simp only
  repeat' first | split | contradiction | decide | intro h;cases h

theorem originated (s v x i a) (h : (book s v x).rights i=some a) :
    ∃ q∈s.entries, serial q.right.b=i ∧ a=(titleOf q.right).asActive (basis s) ∧
      (book s v x).born i=some q.born := by
  cases z : find s.entries i with
  | none => simp [book,Ban.registry,Dates.Roles.register,register,z] at h
  | some q =>
    have u := found _ _ _ z
    simp [book,Ban.registry,Dates.Roles.register,register,z] at h
    exact ⟨q,u.1,u.2,h.symm,by simp [book,Ban.registry,Dates.Roles.register,register,z]⟩

theorem paid (s p v es d rows) (ok : review s p v es d=.ok rows)
    (x z ds l i n) (mem : (x,some (z,ds))∈rows)
    (inside : l∈z.lines) (net : l.action=.paid i n) :
    ∃ e∈through es d, ∃ msg q y, e.uid=l.event ∧ e.what=.payment msg ∧
    q∈s.entries ∧ id q.right.b=(e.deal,msg.forKey) ∧ serial q.right.b=i ∧ msg.units=n ∧
    Qualifies q.right.b ⟨e.uid,e.deal,e.time,msg⟩ ∧ q.born.through e.time=true ∧
    Dates.Roles.Reached (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p) {}
      (through (es.map action) d) z.lines (action e) l y ∧
    n≤q.right.b.units-used y i := by
  obtain ⟨u,y,r⟩ := (Dates.Roles.onTape _ _ _ _ _ _ _ _ _
    ((accepted ..).mp ok).2.2.2 _ _ _ _ mem).mp inside
  obtain ⟨um,_,uid,yes⟩ := Dates.Roles.belongs _ _ _ _ _ _ _ _ _ r
  rw [cut] at um
  obtain ⟨e,em,rfl⟩ := List.mem_map.mp um
  have h := ((okRow ..).mp ((row_iff ..).mp yes).2.1).1
  rw [net] at h
  rw [(eventTime e).1] at uid
  cases a : e.what with
  | delivery k who =>
    simp only [inspect,action,a,delivered_iff] at h
    obtain ⟨_,_,_,_,_,_,j⟩ := h
    exact False.elim (different _ _ _ _ _ _ _ _ j)
  | payment msg =>
    simp only [inspect,action,a,cash_iff] at h
    obtain ⟨c,t,get,day,_,born,qual,limit,claim⟩ := h
    obtain ⟨q,qm,name,rfl,start⟩ := originated _ _ _ _ _ get
    cases Option.some.inj (day.symm.trans start)
    obtain ⟨rfl,rfl⟩ := Change.paid.inj claim
    refine ⟨e,em,msg,q,y,uid,a,qm,(distinct ..).mp name,name,rfl,?_,born,r,?_⟩
    · exact (direct q.right.b ⟨e.uid,e.deal,e.time,msg⟩).mp qual
    unfold room at limit
    change msg.units≤q.right.b.units-used y (serial q.right.b) at limit
    rw [name] at limit;exact limit
end Dogma.Offset.Register.Audit.Catalog
