/- Conteo del período con el primer reloj en 20 y el del visitante en 3. -/
import RestosFiltroTres
namespace PeriodoFiltroTres
open ProgresionesVisitante SelectorTres FiltroTres

def opciones (u : Bool) (s : Nat) := (List.range 27).filter (fun j =>
  let k := s+2^20*j
  normal k && (!u || especial k))
def bloque (r : Nat) := (opciones (r%16==14) (r%27)).map (fun j => r+2^20*j)
def codigos := restos.flatMap bloque

set_option maxHeartbeats 1000000

theorem cantidad (r : Nat) : (bloque r).length=if r%16=14 then 4 else 19 := by
  rw [bloque,List.length_map]
  have h : ∀ s ∈ List.range 27, (opciones true s).length=4 ∧ (opciones false s).length=19 :=
    by decide +kernel
  have v := h (r%27) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  by_cases e : r%16=14
  · rw [if_pos e,beq_iff_eq.mpr e]; exact v.1
  rw [if_neg e,show (r%16==14)=false from by simp [beq_eq_false_iff_ne.mpr e]]
  exact v.2

theorem tamano (L : List Nat) :
    (L.flatMap bloque).length=19*ordinarios L+4*especiales L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,cantidad,ih]
    by_cases e : x%16=14 <;> simp [e,ordinarios,especiales] <;> omega

theorem uno {r k : Nat} (p : r<2^20) :
    k ∈ bloque r ↔ k<27*2^20 ∧ k%2^20=r ∧ permitido k=true := by
  have f (j : Nat) :
      (normal (r%27+2^20*j) && (!(r%16==14) || especial (r%27+2^20*j))) =
      permitido (r+2^20*j) := by
    have y : (r%27+2^20*j)%9=(r+2^20*j)%9 := by
      rw [← Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27),Nat.mod_add_mod,
        Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)]
    have a : (r+2^20*j)%16=r%16 := by omega
    unfold permitido normal especial
    rw [y,Nat.mod_add_mod,a]
    rfl
  simp only [bloque,opciones,List.mem_map,List.mem_filter,List.mem_range,f]
  constructor
  · rintro ⟨j,⟨g,h⟩,rfl⟩
    exact ⟨by omega,by omega,h⟩
  rintro ⟨g,h,t⟩
  refine ⟨k/2^20,⟨by omega,?_⟩,by omega⟩
  rw [show r+2^20*(k/2^20)=k by omega]
  exact t

theorem sinDuplicados {L : List Nat} (a : L.Nodup) (g : ∀ r ∈ L, r<2^20) :
    (L.flatMap bloque).Nodup := by
  induction L with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨b,c⟩ := List.nodup_cons.mp a
    have f := g r (by simp)
    have t : ∀ s ∈ rs, s<2^20 := fun s w => g s (List.mem_cons_of_mem _ w)
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih c t,?_⟩
    · unfold bloque opciones List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.filter
      exact List.Pairwise.imp (fun x => by omega) (List.nodup_range (n:=27))
    intro k p m q e
    subst m
    obtain ⟨s,u,v⟩ := List.mem_flatMap.mp q
    have w := ((uno f).mp p).2.1
    have y := ((uno (t _ u)).mp v).2.1
    exact b ((show s=r by omega) ▸ u)

theorem todos {L : List Nat} (g : ∀ r ∈ L, r<2^20) (k : Nat) :
    k%28311552 ∈ L.flatMap bloque ↔ permitido k=true ∧ k%2^20 ∈ L := by
  have f : permitido (k%28311552)=permitido k := by
    unfold permitido normal especial
    rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 28311552),
        Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 28311552),
        Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 28311552)]
  constructor
  · intro q
    obtain ⟨s,u,v⟩ := List.mem_flatMap.mp q
    obtain ⟨_,w,y⟩ := (uno (g s u)).mp v
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^20 ∣ 28311552)] at w
    rw [f] at y
    exact ⟨y,by rw [w]; exact u⟩
  rintro ⟨a,h⟩
  exact List.mem_flatMap.mpr ⟨_,h,(uno (g _ h)).mpr
    ⟨Nat.mod_lt _ (by decide),Nat.mod_mod_of_dvd _ (by decide),f.trans a⟩⟩

theorem periodo : codigos.Nodup ∧ codigos.length=99238 ∧
    ∀ k, 0<k → (¬ContactoX k 20 3 ↔ k%28311552 ∈ codigos) := by
  obtain ⟨p,u,v,g⟩ := inventario
  have e := congrArg (fun n => 19*n+4*especiales restos) u
  have h := congrArg (fun n => 19*5222+4*n) v
  exact ⟨sinDuplicados p g,(tamano restos).trans (e.trans h),
    fun k b => (caracterizacion b).trans (todos g k).symm⟩

#print axioms cantidad
#print axioms periodo
end PeriodoFiltroTres
