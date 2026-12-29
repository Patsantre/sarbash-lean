import Dogma.FireSeries
set_option autoImplicit false
namespace Dogma.Redress.Fault.Fire
open Ground (Record effort observed)



theorem agreed (v a t xs) (ok : ready v a t xs=true)
    (apart : aliases (obstacleRows a.breach (record a.close t) (entries a t xs))=false) :
    series v a t xs=some (resolve .business v {a with events:=entries a t xs} t) := by
  obtain ⟨nil,_,_,good⟩ := (prepared ..).mp ok
  obtain ⟨same,solid⟩ := compact _ _ _ _ ok
  have eq : invalidRecord {a with events:=entries a t xs} t=invalidRecord a t := by
    simp [invalidRecord,attributed,apart,nil,obstacleRows,aliases] at apart ⊢
  have c : resolve .business v (project v a t xs) t =
      resolve .business v {a with events:=entries a t xs} t := by
    unfold project at same solid ⊢
    simp only [resolve,same,eq,good,solid,degree,preserves]
  simp [series,ok,c]

theorem used (v a t xs) :
    (entries a t xs).any (force v a.breach (record a.close t))=true ↔
    ∃ d ∈ xs, code a t d=.assess ∧ force v a.breach (record a.close t) (event d.accident d.link)=true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e,m,u⟩
    obtain ⟨d,k,h⟩ := List.mem_map.mp m
    obtain ⟨b,c⟩ := List.mem_filter.mp k
    exact ⟨d,b,by simpa using c,by rwa [h]⟩
  · rintro ⟨d,m,h,u⟩
    exact ⟨_,List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨m,by simp [h]⟩,rfl⟩,u⟩

theorem sufficient (v a t xs) (base : Record v a t) :
    series v a t xs=some .force ↔ ready v a t xs=true ∧
      effort a t≠.conflict ∧ observed a t=none ∧
      ∃ d ∈ xs, code a t d=.assess ∧
        force v a.breach (record a.close t) (event d.accident d.link)=true := by
  cases ok : ready v a t xs with
  | false => simp [series,ok]
  | true =>
    obtain ⟨same,solid⟩ := compact _ _ _ _ ok
    have w : Record v (project v a t xs) t :=
      ⟨⟨base.valid.1,base.valid.2.1,same.trans base.valid.2.2⟩,base.act,base.wrong,solid⟩
    rw [series,if_pos ok,Option.some.injEq,Ground.result _ _ _ _ w,forceWins]
    simp only [Ground.prevented,effort,observed,degree,project,preserves,used,true_and]

end Dogma.Redress.Fault.Fire
