/- Criba de una cita simultánea hasta trece pasos en los dos lados
   sin apoyo. Se proyecta a las paridades de los trece primeros pasos. -/
import SincroniaDoble
namespace TreceDoble
open Salidas TresUnos InduccionVecinas InduccionTresClases HuellaPrefijo
open SincroniaDoble ContinuarFiltroTres

def Iguales (n k : Nat) := iterar n (9*k+2)=iterar n (81*k+20)
instance (n k : Nat) : Decidable (Iguales n k) := by unfold Iguales; infer_instance

theorem resto {n k : Nat} (e : Iguales n k)
    (w : peso n (9*k+2)=peso n (81*k+20)+2) : Iguales n (k%2^n) := by
  have x : 9*k+2=9*(k%2^n)+2+2^n*(9*(k/2^n)) := by
    rw [Nat.mul_left_comm (2^n)]
    have := Nat.mod_add_div k (2^n); omega
  have y : 81*k+20=81*(k%2^n)+20+2^n*(81*(k/2^n)) := by
    rw [Nat.mul_left_comm (2^n)]
    have := Nat.mod_add_div k (2^n); omega
  unfold Iguales at *
  rw [x,y,pesoTrasladado,pesoTrasladado] at w
  rw [x,y,trasladar,trasladar,w,Nat.pow_add,Nat.mul_assoc] at e
  rw [show 3^2*(9*(k/2^n))=81*(k/2^n) by omega] at e
  exact Nat.add_right_cancel e

def Pasa (r : Nat) := Iguales 13 r → FiltroTres.siempre 13 r=true
instance (r : Nat) : Decidable (Pasa r) := by unfold Pasa; infer_instance

set_option maxRecDepth 6000
set_option maxHeartbeats 7000000
theorem tabla :
    (∀ i ∈ List.range 128, Pasa (21+64*i) ∧ Pasa (63+64*i)) ∧
    (∀ i ∈ List.range 16, Pasa (303+512*i)) ∧ ¬Iguales 13 (39768215%8192) := by
  decide +kernel

theorem criba {k H : Nat} (g : 1048576≤k) (t : plazo k≤H)
    (d : Doble k H) : ¬Iguales 13 k := by
  intro e
  have h : 24≤H := by
    unfold plazo altura at t
    have := Nat.le_max_left 20 k.log2
    omega
  obtain ⟨_,v⟩ := sincronia (i:=13) (j:=13) g d (by omega) (by omega)
    (by decide) (by decide) e
  have u := resto e v
  obtain ⟨a,b,c⟩ := tabla
  have n : k≠39768215 := by intro z; subst k; exact c u
  obtain ⟨l,_,m⟩ := filtrar (by omega) n t (fun o => d.1 (incluye (.inl rfl) (.inl o)))
  let r := k%8192
  have p : r<2^13 := Nat.mod_lt _ (by decide)
  have y : Pasa r := by
    unfold TresClasesIzquierda.Tres at l
    unfold r at *
    rcases l with w|w|w
    · have e := (a (k%8192/64) (List.mem_range.mpr (by omega))).1
      rw [show 21+64*(k%8192/64)=k%8192 by omega] at e
      exact e
    · have e := b (k%8192/512) (List.mem_range.mpr (by omega))
      rw [show 303+512*(k%8192/512)=k%8192 by omega] at e
      exact e
    have e := (a (k%8192/64) (List.mem_range.mpr (by omega))).2
    rw [show 63+64*(k%8192/64)=k%8192 by omega] at e
    exact e
  exact (FiltroTres.inicial 20 k).mp m 13 (by decide) (by decide) (y u)

#print axioms resto
#print axioms tabla
#print axioms criba
end TreceDoble
