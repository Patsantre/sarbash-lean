import Dogma.BillBounds
set_option autoImplicit false
set_option maxHeartbeats 4900000
namespace Dogma.Interest.Bonds.More

def proceed (p : Period) (curve : Schedule) : State → List Interval → Option State
  | s,[] => some s
  | s,k::ks => (close p curve s k).bind fun z => proceed p curve z ks

def run (p : Period) (curve : Schedule) (ks : List Interval) :=
  (beginAt p curve).bind fun s => proceed p curve s ks

inductive Chain (p : Period) (curve : Schedule) : State → List Interval → State → Prop
  | tail (s) : Chain p curve s [] s
  | add {s k v ks u} : Closing p curve s k v → Chain p curve v ks u →
        Chain p curve s (k::ks) u

theorem sequence (p curve s ks u) : proceed p curve s ks=some u ↔ Chain p curve s ks u := by
  induction ks generalizing s with
  | nil =>
    exact ⟨fun m => by cases Option.some.inj m;exact .tail _,fun k => by cases k;rfl⟩
  | cons a ks ih =>
    rw [proceed,Option.bind_eq_some]
    constructor
    · rintro ⟨v,g,j⟩
      exact .add ((closes ..).mp g) ((ih ..).mp j)
    intro k
    cases k with
    | add m l => exact ⟨_,(closes ..).mpr m,(ih ..).mpr l⟩

theorem audited (p curve ks u) : run p curve ks=some u ↔
    ∃ z, Due (firstFile p) curve z ∧ Trace.Admissible p.file.events ∧
      (∀ e∈p.file.events, e.time.day≤p.last ∧ SameAccount p e) ∧
      Chain p curve (initial p z) ks u := by
  rw [run,Option.bind_eq_some]
  constructor
  · rintro ⟨s,h,a⟩
    obtain ⟨z,v,g,r,rfl⟩ := (start ..).mp h
    exact ⟨z,v,g,r,(sequence ..).mp a⟩
  rintro ⟨z,v,g,r,q⟩
  exact ⟨_,(start ..).mpr ⟨z,v,g,r,rfl⟩,(sequence ..).mpr q⟩

theorem coherent (p curve s ks u) (h : Chain p curve s ks u)
    (m : Trace.Admissible s.history) :
    Trace.Admissible u.history ∧ s.day≤u.day ∧ u.capital≤s.capital ∧
    s.accrued≤u.accrued ∧ u.balance≤s.balance+(u.accrued-s.accrued) ∧
    u.capital+u.balance+u.tendered+s.accrued+s.excess =
      s.capital+s.balance+s.tendered+u.accrued+u.excess := by
  induction h with
  | tail s => exact ⟨m,by omega,by omega,by omega,by omega,rfl⟩
  | add a _ ih =>
    obtain ⟨_,u,_,v,w,x,y,_,_,z⟩ := step _ _ _ _ _ ((closes ..).mpr a)
    obtain ⟨j,i,k,l,r,b⟩ := ih v
    exact ⟨j,by omega,by omega,by omega,by omega,by omega⟩

theorem conserved (p curve ks u) (h : run p curve ks=some u) :
    Trace.Admissible u.history ∧
    (∀ a∈u.history,∀ b∈u.history,a.uid=b.uid → a=b) ∧
    ∃ z, issue (firstFile p) curve=some z ∧ p.last≤u.day ∧ u.capital≤z.capital.units ∧
      u.balance≤z.charge.units+u.accrued ∧
      u.capital+u.balance+u.tendered=z.capital.units+z.charge.units+u.accrued+u.excess := by
  obtain ⟨z,w,v,_,q⟩ := (audited ..).mp h
  obtain ⟨j,k,i,_,c,d⟩ := coherent _ _ _ _ _ q v
  exact ⟨j,fun _ e _ f => Trace.unique_id j e f,z,(issue_iff ..).mpr w,k,i,
    by simpa [initial] using c,by simpa [initial] using d⟩

theorem foreign (p s k)
    (h : ∀ e∈k.payments,e.deal≠p.file.c.bond.deal ∨ e.what.forKey≠p.file.c.bond.key) :
    received p s k=0 := by
  have zero (b : Bond) (t : Moment) (ps : Events)
      (a : ∀ e∈ps,e.deal≠b.deal ∨ e.what.forKey≠b.key) : volume b t ps=0 := by
    induction ps with
    | nil => rfl
    | cons y ys ih =>
      have e : b.direct y=false := Bool.eq_false_iff.mpr fun m => by
        have g := (direct_iff ..).mp m
        exact (a y (by simp)).elim (fun j => j g.1) (fun j => j g.2.1)
      simp [volume,e,ih (fun z w => a z (List.mem_cons_of_mem _ w))]
  exact zero _ _ _ h

end Dogma.Interest.Bonds.More
