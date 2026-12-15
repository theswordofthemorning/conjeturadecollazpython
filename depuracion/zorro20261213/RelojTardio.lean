/- El centro y el vecino derecho tienen cada uno una sola visita admisible
   tras cualquier cantidad de pasos impares desde el corte 21. -/
import UnicaTardia
namespace RamaImpar.Tardia
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000

theorem sitios (t : Nat) :
    peso 21 (origen t)=14 ∧ peso 24 (menor t)=17 ∧
    iterar 24 (menor t)=3*iterar 21 (origen t)+2 ∧
    iterar 21 (origen t)=21497930+43046721*t := by
  unfold origen menor
  rw [(alzarNueve _ _ _).2,(alzarNueve _ _ _).1,(alzar _ _ _).2,(alzar _ _ _).1]
  have q : peso 21 9426031=14 ∧ peso 24 8378695=17 ∧
      iterar 21 9426031=21497930 ∧ iterar 24 8378695=64493792 := by decide +kernel
  rw [q.1,q.2.1,q.2.2.1,q.2.2.2]
  omega

theorem divide {t s : Nat} (d : 2^s∣iterar 21 (origen t)+1) :
    peso (21+s) (origen t)=14+s ∧ peso (24+s) (menor t)=17+s ∧
    iterar (24+s) (menor t)=3*iterar (21+s) (origen t)+2 := by
  obtain ⟨x,y,v,_⟩ := sitios t
  obtain ⟨q,h⟩ := d
  have c : iterar 24 (menor t)+1=2^s*(3*q) := by
    rw [Nat.mul_left_comm]
    omega
  rw [sumaPesos,sumaPesos 24,x,y,pesoUnos (show 2^s∣_ from ⟨q,h⟩),
      pesoUnos (show 2^s∣_ from ⟨3*q,c⟩),Salidas.sumar,Salidas.sumar 21]
  have a := unos h
  have b := unos c
  rw [Nat.mul_left_comm] at b
  omega

def Solo (t s : Nat) : Prop :=
  (∀ m j, Alcanza (21+s) (16+s) (iterar (21+s) (origen t)) m j →
    m=origen t ∧ j=21+s) ∧
  (∀ m j, Alcanza (21+s) (17+s) (iterar (24+s) (menor t)) m j →
    m=menor t ∧ j=24+s)

theorem casoFinito {t s : Nat} (hs : s<19) (d : 2^s∣iterar 21 (origen t)+1) :
    Solo t s := by
  have a := List.all_eq_true.mp tabla s (List.mem_range.mpr hs)
  simp only [comprueba,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨u,b⟩,c⟩ := a
  have l : indice s≤t := by
    by_cases e : t≤indice s
    · obtain ⟨j,g,_⟩ := mismaRacha e d u
      have := Nat.mod_lt 186229 (Nat.two_pow_pos s)
      unfold indice at *
      by_cases z : j=0
      · rw [z,Nat.mul_zero,Nat.add_zero] at g
        omega
      have := Nat.le_mul_of_pos_right (2^s) (by omega : 0<j)
      omega
    omega
  obtain ⟨i,y,z⟩ := mismaRacha l u d
  change origen t=origen (indice s)+9*2^(21+s)*i at z
  have m : menor t=menor (indice s)+2^(21+s+3)*i := by
    unfold menor
    rw [y,Nat.mul_add,Nat.add_assoc,show 21+s+3=24+s by omega,
        Nat.pow_add 2 24 s,Nat.mul_assoc (2^24)]
  obtain ⟨w,_,_⟩ := divide u
  constructor
  · intro v j g
    rw [z,(alzarNueve _ _ _).1,w,show 14+s+2=16+s by omega] at g
    exact ⟨(leer b g).2.1.trans z.symm,(leer b g).2.2⟩
  · intro v j g
    rw [(divide d).2.2,z,(alzarNueve _ _ _).1,w] at g
    have e (x : Nat) :
        3*(x+3^(14+s+2)*i)+2=3*x+2+3^(17+s)*i := by
      rw [show 17+s=14+s+2+1 by omega,Nat.pow_succ 3 (14+s+2),Nat.mul_right_comm (3^(14+s+2))]
      omega
    rw [e] at g
    obtain ⟨g1,g2⟩ := leerTardia c g
    exact ⟨g1.trans m.symm,by omega⟩

theorem cualquierRacha {t s : Nat} (d : 2^s∣iterar 21 (origen t)+1) :
    Solo t s := by
  have e : 2^s∣iterar 24 (menor t)+1 := by
    obtain ⟨q,h⟩ := d
    refine ⟨3*q,?_⟩
    rw [Nat.mul_left_comm]
    have := (sitios t).2.2.1
    omega
  have b : 2^(min s 18)∣iterar 21 (origen t)+1 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)) d
  obtain ⟨u,v⟩ := casoFinito (by omega) b
  have l := escalaRacha (K:=18) (B:=7) (by decide)
  constructor
  · intro m j a
    rw [Salidas.sumar] at a
    obtain ⟨i,p,z⟩ := retrocesoRacha (by decide : 21+2≤16+7) (by decide) d l a
    rw [←Salidas.sumar] at z
    obtain ⟨o,w⟩ := u _ _ z
    exact ⟨o,by omega⟩
  · intro m j a
    rw [Salidas.sumar] at a
    obtain ⟨i,p,z⟩ := retrocesoRacha (by decide : 21+2≤17+7) (by decide) e l a
    rw [←Salidas.sumar] at z
    obtain ⟨o,w⟩ := v _ _ z
    exact ⟨o,by omega⟩

#print axioms sitios
#print axioms divide
#print axioms casoFinito
#print axioms cualquierRacha
end RamaImpar.Tardia
