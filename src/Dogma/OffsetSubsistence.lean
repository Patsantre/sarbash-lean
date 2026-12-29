import Dogma.OffsetPeriods
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Offset.Register.Audit.Dates.Roles.Outlook

def Risk (s : Ledger) (e : Event) (f : Hearing.File) (i a b n : Key) :=
  let z := apply s (.net i a b n)
  z.money=s.money ∧
  ∀ xs, future e.time xs → total xs=room s f.d.passive →
    (∃ ys, SameDates xs ys ∧ total ys=room z f.d.passive) ∧
    (∀ ys, SameDates xs ys → total ys=room z f.d.passive →
      total ys+n=total xs ∧
      ∃ j ∈ xs, ∃ k ∈ ys, e.time.earlier j.due=true ∧ j.due=k.due ∧ k.amount<j.amount)

theorem consequence (g p s e c f i a b n) (actual : Effect g p s e c f i a b n) :
    Risk s e f i a b n := by
  obtain ⟨_,_,pos,real,_,loss,_⟩ := actual
  refine ⟨real,?_⟩
  intro xs later size
  have miss := shortfall _ _ _ later pos (by omega)
  obtain ⟨ys,dates,qty⟩ := miss.1
  refine ⟨⟨ys,dates,by omega⟩,?_⟩
  intro us rel spent
  have total' : total us+n=total xs := by omega
  exact ⟨total',miss.2 _ rel total'⟩




theorem contrast (g m r p v w es d rows) (ok : test .withoutSocial g m r p v w es d=.ok rows)
    (x z ds l i a b n) (mem : (x,some (z,ds)) ∈ rows) (inside : l ∈ z.lines)
    (net : Line.action l=.net i a b n) (protectedDebt : w.kind b≠.other) :
    let u := Ban.registry (register g r) v (column .withoutSocial w) x
    (∃ e s k who c f, Reached m u (runPolicy p) {} (through es d) z.lines e l s ∧
      e.what=.delivery k who ∧ r.copies k=some c ∧ c.act=i ∧ r.acts i=some f ∧
      Risk s e f i a b n) ∧
    (∀ out, test .quotation g m r p v w es d=.ok out →
      ∀ q h a', (q,some (h,a')) ∈ out → ∀ j ∈ h.lines, j.action≠.net i a b n) := by
  obtain ⟨e,s,k,who,c,f,reach,_,_,ty,cp,act,get,_,_,_,_,_,_,result⟩ :=
    Roles.trace g m r p v (column .withoutSocial w) es d rows ok _ _ _ _ _ _ _ _ mem inside net
  refine ⟨⟨e,s,k,who,c,f,reach,ty,cp,act,get,consequence _ _ _ _ _ _ _ _ _ _ result⟩,?_⟩
  intro out proof q h a' someRow j inRow replicated
  exact protectedDebt (Roles.shield g m r p v (column .quotation w) es d out proof
    _ _ _ _ _ _ _ _ someRow inRow replicated).1

end Dogma.Offset.Register.Audit.Dates.Roles.Outlook
