import CodexBCuatroImpares
import CodexBPruebaUnica

/- Codex B · El presupuesto independiente de pasos pares.
   Para cualquier reunión antes del corte 16, el viajero menor
   necesita al menos dos pares más, además de cuatro impares más.
   Se captura todo el prefijo forzado cuando hay igualdad en pares. -/
namespace CodexBDosPares
open Salidas Reinicios CodexBPrecioDeTres CodexBCuatroImpares
variable {x y d j n i : ℕ}
attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem dos_restantes (a : x%589824∈QuinceMenos.pendientes)
    (g : iterar d y=iterar 16 x) (p : peso d y=peso 16 x+2) : 20≤d := by
  by_contra! h
  have v : 2^d<589824 := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (by omega : d≤19)) (by decide)
  have e : 2^d*3^(peso 16 x+2-peso d y)=2^d := by rw [p,Nat.sub_self,pow_zero,mul_one]
  exact v.ne (e.symm.trans (dos a g p.le (by omega)).2)

theorem fuerza (a : x%589824∈QuinceMenos.pendientes)
    (g : iterar d y=iterar 16 x) (p : peso d y=peso 16 x+2+n) :
    20+n≤d ∧ (d=20+n → ∀ i<n, iterar i y%2=1) := by
  induction d generalizing n y with
  | zero => rw [peso] at p;omega
  | succ d ih =>
    cases n with
    | zero => exact ⟨dos_restantes a g (by omega),fun _ i t=>by omega⟩
    | succ n =>
      rw [iterar] at g
      rw [peso] at p
      rcases Nat.mod_two_eq_zero_or_one y with l|l
      · have u := (ih (n:=n+1) g (by omega)).1
        exact ⟨by omega,fun h=>by omega⟩
      obtain ⟨u,f⟩ := ih (n:=n) g (by omega)
      refine ⟨by omega,?_⟩
      rintro t (_|i) h
      · rwa [iterar]
      rw [iterar]
      exact f (by omega) _ (by omega)

theorem traslado (a : x%589824∈QuinceMenos.pendientes) (u : j≤16)
    (g : iterar d y=iterar j x) (p : peso d y=peso j x+2+n) :
    j+4+n≤d ∧ (d=j+4+n → ∀ i<n, iterar i y%2=1) := by
  obtain ⟨s,v⟩ := Nat.exists_eq_add_of_le u
  have e : iterar (d+s) y=iterar 16 x := by rw [v,sumar d,sumar j,g]
  have q : peso (d+s) y=peso 16 x+2+n := by rw [v,Cota.sumaPeso d,Cota.sumaPeso j,g];omega
  have h := fuerza a e q
  exact ⟨by omega,fun t=>h.2 (by omega)⟩

def pares (d x : ℕ) := d-peso d x

theorem ambos (a : x%589824∈QuinceMenos.pendientes) (u : j≤16)
    (l : y<x) (g : iterar d y=iterar j x) :
    peso j x+4≤peso d y ∧ pares j x+2≤pares d y ∧ j+6≤d := by
  have h := todas a u l g
  obtain ⟨n,p⟩ := Nat.exists_eq_add_of_le (show peso j x+2≤peso d y by omega)
  have v := (traslado a u g p).1
  have f := CodexBTrazo.cota j x
  unfold pares
  omega

theorem empate (a : x%589824∈QuinceMenos.pendientes) (u : j≤16)
    (l : y<x) (g : iterar d y=iterar j x) (p : pares d y=pares j x+2) :
    ∃ q, d=j+6+q ∧ peso d y=peso j x+4+q ∧ 2^(q+2)∣y+1 := by
  obtain ⟨q,h⟩ := Nat.exists_eq_add_of_le (todas a u l g)
  have b := CodexBTrazo.cota j x
  have c := CodexBTrazo.cota d y
  unfold pares at p
  refine ⟨q,by omega,h,(RamaImpar.racha _ _).mp ?_⟩
  exact (traslado (n:=q+2) a u g (by omega)).2 (by omega)

end CodexBDosPares
#print axioms CodexBDosPares.dos_restantes
#print axioms CodexBDosPares.fuerza
#print axioms CodexBDosPares.ambos
#print axioms CodexBDosPares.empate
