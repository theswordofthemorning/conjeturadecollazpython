/- La fecha común 14 también queda excluida por las huellas. -/
import VecinaCatorce
namespace CatorceDoble
open Salidas TresUnos InduccionVecinas InduccionTresClases HuellaPrefijo
open SincroniaDoble TreceDoble

def Fila (r : Nat) := Iguales 14 r →
    FiltroTres.siempre 14 r=true ∨ FiltroTres.siempre 8 (r%256)=true ∨ r=2133
instance (r : Nat) : Decidable (Fila r) := by unfold Fila; infer_instance

set_option maxRecDepth 7000 in
set_option maxHeartbeats 7000000 in
theorem tabla :
    (∀ i ∈ List.range 256, Fila (21+64*i) ∧ Fila (63+64*i)) ∧
    (∀ i ∈ List.range 32, Fila (303+512*i)) ∧ ¬Iguales 14 (39768215%16384) := by
  decide +kernel

theorem criba {k H : Nat} (g : 1048576≤k) (t : plazo k≤H)
    (d : Doble k H) : ¬Iguales 14 k := by
  intro e
  have h : 24≤H := by
    unfold plazo altura at t
    have := Nat.le_max_left 20 k.log2
    omega
  obtain ⟨_,v⟩ := sincronia (i:=14) (j:=14) g d (by omega) (by omega)
    (by decide) (by decide) e
  have u := resto e v
  obtain ⟨a,b,c⟩ := tabla
  have n : k≠39768215 := by intro z; subst k; exact c u
  obtain ⟨l,_,m⟩ := filtrar (by omega) n t (fun o => d.1 (incluye (.inl rfl) (.inl o)))
  have y : Fila (k%16384) := by
    unfold TresClasesIzquierda.Tres at l
    rcases l with w|w|w
    · have e := (a (k%16384/64) (List.mem_range.mpr (by omega))).1
      rw [show 21+64*(k%16384/64)=k%16384 by omega] at e
      exact e
    · have e := b (k%16384/512) (List.mem_range.mpr (by omega))
      rw [show 303+512*(k%16384/512)=k%16384 by omega] at e
      exact e
    have e := (a (k%16384/64) (List.mem_range.mpr (by omega))).2
    rw [show 63+64*(k%16384/64)=k%16384 by omega] at e
    exact e
  have z := (FiltroTres.inicial 20 k).mp m
  rcases y u with q|q|q
  · exact z 14 (by decide) (by decide) q
  · rw [Nat.mod_mod_of_dvd k (by decide : 256 ∣ 16384)] at q
    exact z 8 (by decide) (by decide) q
  exact d.2 (VecinaCatorce.apoyo q (by omega))

theorem tarde {k H i j : Nat} (g : 1048576≤k) (t : plazo k≤H)
    (n : Doble k H) (li : i≤H) (lj : j≤H) (ui : i≤400) (uj : j≤400)
    (e : iterar i (9*k+2)=iterar j (81*k+20)) : i=j ∧ 15≤i := by
  have w := (sincronia g n li lj ui uj e).1
  subst j
  refine ⟨rfl,Nat.le_of_not_lt ?_⟩
  intro b
  apply criba g t n
  unfold Iguales
  rw [show 14=i+(14-i) by omega,sumar,sumar,e]

#print axioms tabla
#print axioms criba
#print axioms tarde
end CatorceDoble
