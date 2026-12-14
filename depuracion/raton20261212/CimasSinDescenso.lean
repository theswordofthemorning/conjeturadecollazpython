/- El reloj propio aumentado en un quinto aún deja infinitas cimas. -/
import RelojesMarcas
namespace Extensiones
open Salidas TresUnos Copa SieteRelojes PlazoRama PruebaM

theorem por_cinco {k : Nat} (hk : 11≤k) : 12*6^(6*k)≤9^(5*k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.mul_add,Nat.mul_add 5,Nat.pow_add,Nat.pow_add 9,←Nat.mul_assoc,
    Nat.pow_mul 6 6 n,Nat.pow_mul 9 5 n]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

def plazoU (b : Nat) := 6*b/5

theorem escala_propia {b : Nat} (hb : 55≤b) : 12*6^(plazoU b)≤9^b := by
  have ht := por_cinco (k:=b/5) (by omega)
  have hu := Nat.mul_le_mul ht (Nat.pow_le_pow_left (by decide : 6≤9) (b%5))
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,
    show 5*(b/5)+b%5=b by omega,show 6*(b/5)+b%5=plazoU b by unfold plazoU; omega] at hu
  exact hu

theorem fisico_marca {m b : Nat} (hb : 55≤b) (hm : m≤plazoU b) (i : Nat) :
    Cita m (U i) (U b) ↔ marca m i=marca m b := by
  have hh := Nat.le_trans (Nat.mul_le_mul_left 12
    (Nat.pow_le_pow_right (by decide : 0<6) hm)) (escala_propia hb)
  constructor
  · rintro ⟨t,u,ht,hu,he⟩
    exact (forzar_relojes ht hu hh he).2
  intro he
  exact ⟨m,m,Nat.le_refl _,Nat.le_refl _,congrArg Prod.fst he⟩

theorem cimas_u {n e : Nat} (hn : 0<n) (he : e=2*n-1 ∨ e=2*n) : iterar 3 (Z e)=U n := by
  rcases he with rfl|rfl
  · rw [show 3=2+1 by decide,sumar,a_rama hn,doble]
    simp [iterar,T]
  have hu : Z (2*n)=8*U n := by
    have h := suma_uno (2*n)
    rw [Nat.pow_mul,show 3^2=9 by decide,←nueve] at h
    omega
  rw [hu,show 8*U n=0+2^3*U n by simp,trasladar]
  simp [iterar,peso,T]

theorem sin_cita_cimas {b : Nat} (hb : 55≤b) (hi : Inicial (plazoU b) b)
    {i e f : Nat} (hp : 0<i) (hl : i<b) (he : e=2*i-1 ∨ e=2*i) (hf : f=2*b-1 ∨ f=2*b) :
    ¬ Cita (plazoU b) (Z e) (Z f) := by
  rintro ⟨t,u,ht,hu,htv⟩
  apply hi i hp hl
  apply (fisico_marca hb (Nat.le_refl _) i).mp
  refine ⟨t,u,ht,hu,?_⟩
  rw [←cimas_u hp he,←cimas_u (by omega : 0<b) hf,←sumar,←sumar,
      Nat.add_comm 3 t,Nat.add_comm 3 u,sumar,sumar u 3,htv]

theorem sin_descenso {r : Nat} (hr : 28≤r) :
    ∃ b, 2*r≤b ∧ b≤5*r ∧ Inicial (plazoU b) b ∧
      (∀ i, 0<i → i<b → ¬ Cita (plazoU b) (U i) (U b)) ∧
      ∀ i e f, 0<i → i<b → (e=2*i-1 ∨ e=2*i) → (f=2*b-1 ∨ f=2*b) →
        ¬ Cita (plazoU b) (Z e) (Z f) := by
  obtain ⟨b,_,hl,ht,_,hn⟩ := hueco (5*r) (6*r) (by omega)
  have hb : 55≤b := by omega
  have hi := hn (plazoU b) (by unfold plazoU; omega)
  refine ⟨b,by omega,hl,hi,?_,fun _ _ _ hp hq he hf => sin_cita_cimas hb hi hp hq he hf⟩
  exact fun i hp hq hc => hi i hp hq ((fisico_marca hb (Nat.le_refl _) i).mp hc)

#print axioms por_cinco
#print axioms escala_propia
#print axioms fisico_marca
#print axioms cimas_u
#print axioms sin_cita_cimas
#print axioms sin_descenso
end Extensiones
