import PrimeraFranja
import ParesCriticos

/- Una visita de Siracusa se expande en pasos del atajo T.
   Los instantes intermedios añadidos son todos pares. -/
namespace Visitas
open Salidas Reinicios PrimeraAfin FranjaCritica
variable {r x y j k : ℕ}

theorem tras_par (k y : ℕ) :
    iterar k (2^k*y)=y ∧ peso k (2^k*y)=0 ∧ Visitas.unos k (2^k*y)=0 ∧
    ∀ i<k, iterar i (2^k*y)%2=0 := by
  induction k with
  | zero => simp [iterar,peso,Visitas.unos]
  | succ k ih =>
    have e : 2^(k+1)*y%2=0 := by rw [pow_succ',mul_assoc]; omega
    have a : T (2^(k+1)*y)=2^k*y := by
      rw [T,ite_eq_left e,pow_succ',mul_assoc]
      omega
    rw [iterar,peso,Visitas.unos,cuno,a,e]
    refine ⟨ih.1,by simp [ih.2.1],by simp [ih.2.2.1],?_⟩
    intro i hi
    cases i with
    | zero => exact e
    | succ i =>
      rw [iterar,a]
      exact ih.2.2.2 i (by omega)

theorem datos_paso (h : x%2=1) :
    siracusa x%2=1 ∧ ∃ k, valuacion x=k+1 ∧ T x=2^k*siracusa x := by
  have a : 2^valuacion x * siracusa x=3*x+1 :=
    Nat.ordProj_mul_ordCompl_eq_self (3*x+1) 2
  have b : siracusa x%2=1 := by
    have d : ¬ 2 ∣ siracusa x := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 3*x+1≠0)
    omega
  have g : valuacion x≠0 := by
    intro f
    rw [f,pow_zero,one_mul] at a
    omega
  obtain ⟨k,t⟩ := Nat.exists_eq_succ_of_ne_zero g
  rw [t,pow_succ',mul_assoc] at a
  refine ⟨b,k,t,?_⟩
  rw [T,ite_eq_right (by omega)]
  omega

theorem paso_impar (h : x%2=1) :
    siracusa x%2=1 ∧
    iterar (valuacion x) x=siracusa x ∧
    peso (valuacion x) x=1 ∧
    Visitas.unos (valuacion x) x=(if valuacion x=1 then 1 else 0) ∧
    ∀ i, 0 < i → i<valuacion x → iterar i x%2=0 := by
  obtain ⟨p,k,l,t⟩ := datos_paso h
  obtain ⟨a,b,c,d⟩ := tras_par k (siracusa x)
  rw [l,iterar,peso,Visitas.unos,cuno,t,a,h,b,c,add_zero,add_zero]
  refine ⟨p,rfl,rfl,?_,?_⟩
  · cases k with
    | zero => simp [p]
    | succ k =>
      have v : 2^(k+1)*siracusa x%2=0 := by rw [pow_succ',mul_assoc];omega
      simp [v]
  · rintro (_|i) hi g
    · omega
    · rw [iterar,t]
      exact d i (by omega)

theorem traduce_reloj (h : x%2=1) (g : y%2=1) (p : primera y r x) :
    ∃ j, Inicial j x ∧ iterar j x=y ∧ peso j x=r ∧ Visitas.unos j x=cuenta r x := by
  induction r generalizing x with
  | zero => exact ⟨0,by intro i hi;omega,p.1,rfl,rfl⟩
  | succ r ih =>
    obtain ⟨z,u,v,w,a⟩ := paso_impar h
    have q : primera y r (siracusa x) := by
      constructor
      · simpa only [Function.iterate_succ_apply] using p.1
      · intro i hi
        simpa only [Function.iterate_succ_apply] using p.2 (i+1) (by omega)
    obtain ⟨j,k,b,c,d⟩ := ih z q
    have f : iterar (valuacion x+j) x=y := by rw [Salidas.sumar,u,b]
    refine ⟨valuacion x+j,?_,f,?_,?_⟩
    · intro i hi
      rw [f]
      rcases Nat.lt_or_ge i (valuacion x) with e|e
      · by_cases t : i=0
        · rw [t]
          exact p.2 0 (by omega)
        · intro l
          have m := a i (by omega) e
          rw [l] at m
          omega
      · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le e
        rw [Salidas.sumar,u,←b]
        exact k i (by omega)
    · rw [Cota.sumaPeso,v,u,c,add_comm]
    · rw [une_unos,u,w,d,cuenta]

end Visitas

#print axioms Visitas.datos_paso
#print axioms Visitas.paso_impar
#print axioms Visitas.traduce_reloj
