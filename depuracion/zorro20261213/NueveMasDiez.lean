/- El segundo impar de la salida PII sólo podría abrir una ruta por
   9Y+10. Tres longitudes necesitan un control adicional. -/
import SeisParesSieteImpares
import SalidaSinDerecha
namespace RamaImpar.PIP
open Salidas Reinicios AlturaVecinas Tardia
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
attribute [local irreducible] iterar peso T

def cortas (f : Nat × Nat) : Bool :=
  let N := f.1+9*2^20*f.2
  (List.range 3).all fun s =>
    limpia (21+s) 0 (26+s) 0 (18+s) (9*iterar (21+s) N+10)

theorem mueveNueve {n h : Nat} (a : Listo n h (peso h n+4) (9*iterar h n+10)) (i : Nat) :
    Listo (n+9*2^h*i) h (peso h n+4) (9*iterar h (n+9*2^h*i)+10) := by
  have v := subeListo a i
  rw [(alzarNueve _ _ _).1,show 9*(iterar h n+3^(peso h n+2)*i)+10=
      9*iterar h n+10+3^(peso h n+4)*i by
        rw [show peso h n+4=2+(peso h n+2) by omega,Nat.pow_add 3 2,
            Nat.mul_assoc (3^2)]
        omega]
  exact v

theorem descartaNueve {b k t s : Nat} (f : ladoSolo (b,k)=true)
    (c : cortas (b,k)=true) (d : 2^(1+s)∣iterar 20 (b+9*2^20*t)+1) :
    ¬ Listo (b+9*2^20*t) (21+s) (18+s) (9*iterar (21+s) (b+9*2^20*t)+10) := by
  obtain ⟨_,w,r,_,_⟩ := datos f t
  by_cases l : s<3
  · simp only [ladoSolo,Bool.and_eq_true,decide_eq_true_eq] at f
    obtain ⟨⟨⟨_,_,_,_,w0,g,_⟩,_⟩,_⟩ := f
    have g1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1+s≤18)) g
    have p : ∀ u, 2^(1+s)∣iterar 20 (b+9*2^20*u)+1 →
        peso (21+s) (b+9*2^20*u)+4=18+s := by
      intro u q
      rw [show 21+s=20+(1+s) by omega,sumaPesos,(alzarNueve _ _ _).2,w0,pesoUnos q]
      omega
    let N := b+9*2^20*k
    have a := List.all_eq_true.mp c s (List.mem_range.mpr l)
    change limpia (21+s) 0 (26+s) 0 (18+s) (9*iterar (21+s) N+10)=true at a
    obtain ⟨v,o,z⟩ := indiceDesde b 20 (1+s) (max k t)
    obtain ⟨i,_,x⟩ := mismaRacha (show t≤v by omega) d z
    obtain ⟨j,_,y⟩ := mismaRacha (show k≤v by omega) g1 z
    rw [←Nat.add_assoc 20 1 s, show 20+1=21 by rfl] at x y
    intro u
    rw [←p t d] at u
    have v1 := mueveNueve u i
    rw [←x,y,p t d,(alzarNueve (21+s) _ j).1] at v1
    have e : 9*(iterar (21+s) N+3^(peso (21+s) N+2)*j)+10=
        9*iterar (21+s) N+10+3^(18+s)*j := by
      rw [←p k g1,show peso (21+s) (b+9*2^20*k)+4=2+(peso (21+s) N+2) by unfold N; omega,
          Nat.pow_add 3 2,Nat.mul_assoc (3^2)]
      omega
    rw [e] at v1
    obtain ⟨m,j',_,_,v2⟩ := v1
    exact (leer a v2).1 rfl
  · obtain ⟨z,h⟩ := d
    have a := unos h
    rw [←Salidas.sumar,←Nat.add_assoc 20 1 s,show 20+1=21 by rfl] at a
    have co : 3∣z := by
      have v : 3∣2^(1+s)*z := by rw [←h]; omega
      have cp : Nat.Coprime 3 (2^(1+s)) := (show Nat.Coprime 3 2 by decide).pow_right _
      exact cp.dvd_of_dvd_mul_left v
    obtain ⟨u,e⟩ := co
    rw [e,←Nat.mul_assoc,←Nat.pow_succ 3] at a
    have g : 3^5∣iterar (21+s) (b+9*2^20*t)+1 := by
      rw [a]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega)) _
    obtain ⟨y,eq⟩ := g
    rintro ⟨m,j,_,_,v⟩
    exact sinNueve (by omega) (by omega) eq v

#print axioms descartaNueve
end RamaImpar.PIP
